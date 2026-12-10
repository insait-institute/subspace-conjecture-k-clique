module

public import Mathlib.Data.List.OfFn
public import SubspaceClique.Complexity
public import SubspaceClique.TimedGraph

/-! A concrete adjacency-matrix encoding for the deterministic reduction. -/

@[expose] public section

namespace SubspaceClique

/-- A graph is stored as a symmetric, loopless adjacency matrix in row-major order. -/
structure GraphMatrix where
  n : ℕ
  bits : List Bool
  length_bits : bits.length = n * n
  symmetric : ∀ i j : Fin n,
    bits[(finProdFinEquiv (i, j)).val]?.getD false =
      bits[(finProdFinEquiv (j, i)).val]?.getD false
  loopless : ∀ i : Fin n, bits[(finProdFinEquiv (i, i)).val]?.getD false = false

namespace GraphMatrix

/-- A unary vertex count followed by the row-major adjacency matrix. -/
def word (M : GraphMatrix) : List Bool := List.replicate M.n true ++ false :: M.bits

@[simp] theorem word_length (M : GraphMatrix) : M.word.length = M.n + 1 + M.n * M.n := by
  simp only [word, List.length_append, List.length_replicate, List.length_cons, M.length_bits]
  omega

@[simp] theorem word_prefix (M : GraphMatrix) : (M.word.takeWhile id).length = M.n := by
  unfold word
  generalize M.n = n
  induction n with
  | zero => rfl
  | succ n => simp [List.replicate_succ]

theorem word_injective : Function.Injective word := by
  intro M N h
  have hn : M.n = N.n := by
    simpa using congrArg (fun w : List Bool => (w.takeWhile id).length) h
  cases M with
  | mk m a ha hsa hla =>
    cases N with
    | mk n b hb hsb hlb =>
      change m = n at hn
      subst n
      simp only [word, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      subst b
      rfl

/-- Read one matrix entry, forgetting its symmetry and looplessness proofs. -/
def edgeBit (M : GraphMatrix) (i j : Fin M.n) : Bool :=
  M.bits[(finProdFinEquiv (i, j)).val]?.getD false

theorem word_edgeBit (M : GraphMatrix) (i j : Fin M.n) :
    M.word[M.n + 1 + (finProdFinEquiv (i, j)).val]?.getD false = M.edgeBit i j := by
  have h : (List.replicate M.n true ++ [false]).length ≤
      M.n + 1 + (finProdFinEquiv (i, j)).val := by simp
  rw [show M.word = (List.replicate M.n true ++ [false]) ++ M.bits by simp [word],
    List.getElem?_append_right h]
  simp [edgeBit]

def graph (M : GraphMatrix) : SimpleGraph (Fin M.n) where
  Adj i j := M.edgeBit i j = true
  symm := ⟨fun i j h => (M.symmetric j i).trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((M.loopless i).symm.trans h)⟩

instance (M : GraphMatrix) : DecidableRel M.graph.Adj :=
  fun i j => inferInstanceAs (Decidable (M.edgeBit i j = true))

/-- Enumerate adjacency bits in row-major order. -/
def graphBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  List.ofFn fun a : Fin (n * n) => decide (G.Adj (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)

private theorem graphBits_at {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    (graphBits G)[(finProdFinEquiv (i, j)).val]?.getD false = decide (G.Adj i j) := by
  simp only [graphBits, List.getElem?_ofFn, dite_eq_left (finProdFinEquiv (i, j)).isLt,
    Option.getD_some]
  change decide (G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = decide (G.Adj i j)
  rw [Equiv.symm_apply_apply]

/-- Enumerate all entries of a decidable graph on numbered vertices. -/
def ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : GraphMatrix where
  n := n
  bits := graphBits G
  length_bits := List.length_ofFn
  symmetric := by
    intro i j
    rw [graphBits_at, graphBits_at]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (show G.Adj i j ↔ G.Adj j i from
      ⟨fun h => h.symm, fun h => h.symm⟩)
  loopless := by
    intro i
    rw [graphBits_at]
    exact decide_eq_false G.irrefl

@[simp] theorem ofGraph_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofGraph G).n = n := rfl

@[simp] theorem ofGraph_graph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofGraph G).graph = G := by
  ext i j
  let a : Fin n := i
  let b : Fin n := j
  change (graphBits G)[(finProdFinEquiv (a, b)).val]?.getD false = true ↔ G.Adj a b
  rw [graphBits_at G a b, decide_eq_true_eq]

end GraphMatrix

/-- An encoded instance stores the graph and its separate natural-number parameter. -/
abbrev MatrixClique := ℕ × GraphMatrix

def matrixCliqueEncoding : Complexity.InstanceEncoding MatrixClique where
  parameter := Prod.fst
  word := fun a => a.2.word
  injective := by
    intro x y he
    change (x.1, x.2.word) = (y.1, y.2.word) at he
    exact Prod.ext (congrArg (Prod.fst : ℕ × List Bool → ℕ) he)
      (GraphMatrix.word_injective (congrArg (Prod.snd : ℕ × List Bool → List Bool) he))

/-- The source problem in the standard adjacency-matrix representation. -/
def matrixCliqueYes (x : MatrixClique) : Prop := x.1 ≤ x.2.graph.cliqueNum

/-- The target yes cases have an exact full clique in a graph colorable with its parameter. -/
def matrixGapYes (x : MatrixClique) : Prop :=
  x.2.graph.Colorable x.1 ∧ x.2.graph.cliqueNum = x.1

/-- The target no cases meet the strict real-power gap on the same class of graphs. -/
def matrixGapNo (ε : ℝ) (x : MatrixClique) : Prop :=
  x.2.graph.Colorable x.1 ∧ (x.2.graph.cliqueNum : ℝ) < (x.1 : ℝ) ^ ε

end SubspaceClique
