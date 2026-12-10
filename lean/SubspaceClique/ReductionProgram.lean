module

public import SubspaceClique.Parameters
public import SubspaceClique.RamBounds

/-! A fixed deterministic RAM program for the online part of the clique reduction. -/

@[expose] public section

namespace SubspaceClique

open Complexity

namespace ReductionProgram

def one : RamExpr := .lit 1
def zero : RamExpr := .lit 0
def get (slot : ℕ) : RamExpr := .load (.lit slot)
def put (slot : ℕ) (value : RamExpr) : RamCommand := .store (.lit slot) value
def entry (slot : ℕ) : RamExpr := .setupAt (.lit slot)

local infixl:65 " +ᵉ " => RamExpr.binary RamBinOp.add
local infixl:70 " *ᵉ " => RamExpr.binary RamBinOp.mul
local infixl:70 " /ᵉ " => RamExpr.binary RamBinOp.div
local infixl:70 " %ᵉ " => RamExpr.binary RamBinOp.mod
local infixr:80 " ^ᵉ " => RamExpr.binary RamBinOp.pow
local infix:50 " <ᵉ " => RamExpr.binary RamBinOp.lt
local infix:50 " =ᵉ " => RamExpr.binary RamBinOp.eq
local infixr:40 " &ᵉ " => RamExpr.binary RamBinOp.and
local infixr:35 " |ᵉ " => RamExpr.binary RamBinOp.or
local infixr:10 " ;; " => RamCommand.seq

def order : RamExpr := get 0
def digits : RamExpr := get 1
def labelCount : RamExpr := get 2
def vertices : RamExpr := get 3

def siteCount : RamExpr := entry 1
def labelBase : RamExpr := entry 2
def alphabet : RamExpr := entry 3
def validTable : RamExpr := entry 4
def compatibilityTable : RamExpr := entry 5
def exposureTable : RamExpr := entry 6
def decoderTable : RamExpr := entry 7

def digit (base data index : RamExpr) : RamExpr := data /ᵉ (base ^ᵉ index) %ᵉ base

def copiedOrder : RamExpr := .parameter *ᵉ order

def chooseDigitsStep : RamExpr :=
  .branch ((alphabet ^ᵉ get 5) <ᵉ copiedOrder) (get 5 +ᵉ one) (get 5)

/-- Increase the digit count until the alphabet can encode all colored copies. -/
def chooseDigits : RamExpr :=
  .fold 4 5 copiedOrder one chooseDigitsStep

/-- The two row-major vertex IDs for the current matrix cell. -/
def leftVertex : RamExpr := get 6 /ᵉ vertices
def rightVertex : RamExpr := get 6 %ᵉ vertices

def leftSite : RamExpr := get 7
def rightSite : RamExpr := get 8
def leftLabels : RamExpr := get 9
def rightLabels : RamExpr := get 10

def sitePair : RamExpr := leftSite *ᵉ siteCount +ᵉ rightSite

def leftLabel (i : RamExpr) : RamExpr := digit labelBase leftLabels i
def rightLabel (i : RamExpr) : RamExpr := digit labelBase rightLabels i

def labelPair (i : RamExpr) : RamExpr :=
  (sitePair *ᵉ labelBase +ᵉ leftLabel i) *ᵉ labelBase +ᵉ rightLabel i

def checkComponent (i : RamExpr) : RamExpr :=
  digit (.lit 2) validTable (leftSite *ᵉ labelBase +ᵉ leftLabel i) &ᵉ
  digit (.lit 2) validTable (rightSite *ᵉ labelBase +ᵉ rightLabel i) &ᵉ
  digit (.lit 2) compatibilityTable (labelPair i)

def checkComponents : RamExpr :=
  .fold 11 12 digits one (get 12 &ᵉ checkComponent (get 11))

/-- Decode one input vertex number by accumulating its base-alphabet digits. -/
def decodeColor (i : RamExpr) : RamExpr :=
  .fold 13 14 digits zero
    (get 14 +ᵉ
      digit alphabet decoderTable (labelPair (get 13) *ᵉ .parameter +ᵉ i) *ᵉ
        (alphabet ^ᵉ get 13))

def checkInputEdge (i j : RamExpr) : RamExpr :=
  .letValue 15 (decodeColor i) <| .letValue 16 (decodeColor j) <|
  ((get 15 /ᵉ order) =ᵉ i) &ᵉ ((get 16 /ᵉ order) =ᵉ j) &ᵉ
    .inputBit (order +ᵉ one +ᵉ ((get 16 %ᵉ order) +ᵉ order *ᵉ (get 15 %ᵉ order)))

def checkColorPair (i j : RamExpr) : RamExpr :=
  .branch ((i <ᵉ j) &ᵉ digit (.lit 2) exposureTable
    ((sitePair *ᵉ .parameter +ᵉ i) *ᵉ .parameter +ᵉ j)) (checkInputEdge i j) one

def checkAllColorPairs : RamExpr :=
  .fold 17 18 .parameter one
    (get 18 &ᵉ .fold 19 20 .parameter one (get 20 &ᵉ checkColorPair (get 17) (get 19)))

/-- The computation of one output adjacency bit. -/
def matrixCell : RamExpr :=
  .letValue 7 (leftVertex /ᵉ labelCount) <| .letValue 8 (rightVertex /ᵉ labelCount) <|
  .letValue 9 (leftVertex %ᵉ labelCount) <| .letValue 10 (rightVertex %ᵉ labelCount) <|
    .branch (leftSite =ᵉ rightSite) zero (checkComponents &ᵉ checkAllColorPairs)

def header (n : RamExpr) : RamCommand :=
  .emitTable 6 n one ;; .emitBit zero

/-- Emit the fixed two-vertex graph of the appropriate answer. -/
def trivialOutput : RamCommand :=
  .setParameter (.lit 2) ;; header (.lit 2) ;; .emitBit zero ;;
  .emitBit trivialYes ;; .emitBit trivialYes ;; .emitBit zero
where
  trivialYes : RamExpr :=
    (.parameter =ᵉ zero) |ᵉ ((.parameter =ᵉ one) &ᵉ (zero <ᵉ order))

/-- Emit the ordinary packed instance. Every output bit is written explicitly. -/
def packedOutput : RamCommand :=
  put 1 chooseDigits ;;
  put 2 (labelBase ^ᵉ digits) ;;
  put 3 (siteCount *ᵉ labelCount) ;;
  .setParameter siteCount ;;
  header vertices ;;
  .emitTable 6 (vertices *ᵉ vertices) matrixCell

/-- One program handles all source parameters and all finite input graphs. -/
def onlineProgram : RamCommand :=
  put 0 .unaryPrefix ;;
  .branch ((.parameter <ᵉ .lit 2) |ᵉ (order =ᵉ zero)) trivialOutput packedOutput

theorem chooseDigits_prefix (s : RamState) {A : ℕ} (hA : 1 < A)
    (hsetup : s.setup[3]?.getD 0 = A) (i : ℕ) :
    RamExpr.foldValue s 4 5 one chooseDigitsStep i =
      min (1 + i)
        (extensionExponent (q := A) (r := 1) 1 (s.input.1 * s.registers 0) hA Nat.one_pos) := by
  let n := s.input.1 * s.registers 0
  let d := extensionExponent (q := A) (r := 1) 1 n hA Nat.one_pos
  have hd : 1 ≤ d := (extensionExponent_spec 1 n hA Nat.one_pos).1
  have hn : n ≤ A ^ d := by simpa [d] using (extensionExponent_spec 1 n hA Nat.one_pos).2
  have hcmp (i : ℕ) (hi : 1 ≤ i) : A ^ i < n ↔ i < d := by
    constructor
    · intro h
      by_contra! hle
      exact h.not_ge (hn.trans (Nat.pow_le_pow_right (by omega) hle))
    · intro h
      by_contra! hle
      exact h.not_ge (extensionExponent_min 1 n hA Nat.one_pos hi (by simpa using hle))
  change _ = min (1 + i) d
  induction i with
  | zero => simp [RamExpr.foldValue, one, RamExpr.eval, iterateIndexed, Nat.min_eq_left hd]
  | succ i ih =>
    rw [RamExpr.foldValue_succ, ih]
    have hstep : (chooseDigitsStep.eval ((s.write 4 i).write 5 (min (1 + i) d))).1 =
        if A ^ min (1 + i) d < n then min (1 + i) d + 1 else min (1 + i) d := by
      by_cases hp : A ^ min (1 + i) d < n
      · simp [chooseDigitsStep, alphabet, entry, copiedOrder, order, get, one,
          RamExpr.eval, RamBinOp.eval, RamState.write, hsetup, n, hp]
      · simp [chooseDigitsStep, alphabet, entry, copiedOrder, order, get, one,
          RamExpr.eval, RamBinOp.eval, RamState.write, hsetup, n, hp]
    rw [hstep]
    by_cases h : 1 + i < d
    · have hmin : min (1 + i) d = 1 + i := Nat.min_eq_left h.le
      have hp := (hcmp (1 + i) (by omega)).mpr h
      rw [hmin, ite_eq_left hp, Nat.min_eq_left (by omega)]
      omega
    · have hmin : min (1 + i) d = d := Nat.min_eq_right (by omega)
      rw [hmin, ite_eq_right hn.not_gt, Nat.min_eq_right (by omega)]

/-- The runtime's digit count is the least positive packing length. -/
theorem chooseDigits_value (s : RamState) {A : ℕ} (hA : 1 < A)
    (hsetup : s.setup[3]?.getD 0 = A) :
    (chooseDigits.eval s).1 =
      extensionExponent (q := A) (r := 1) 1 (s.input.1 * s.registers 0) hA Nat.one_pos := by
  let n := s.input.1 * s.registers 0
  have hp : n ≤ A ^ (n + 1) :=
    (show n ≤ 2 ^ n from Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_left (show 2 ≤ A by omega) n).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)))
  have hdmax : extensionExponent (q := A) (r := 1) 1 n hA Nat.one_pos ≤ n + 1 :=
    extensionExponent_min 1 n hA Nat.one_pos (by omega) (by simpa using hp)
  unfold chooseDigits
  rw [RamExpr.fold_eval_value]
  have hbound : (copiedOrder.eval s).1 = n := by
    simp [copiedOrder, order, get, n, RamExpr.eval, RamBinOp.eval]
  rw [hbound, chooseDigits_prefix s hA hsetup]
  exact Nat.min_eq_right (hdmax.trans_eq (Nat.add_comm n 1))

end ReductionProgram

end SubspaceClique
