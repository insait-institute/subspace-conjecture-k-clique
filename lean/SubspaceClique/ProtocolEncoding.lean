module

public import SubspaceClique.PackedGraph

/-! A row-major numeric encoding of the tables of a packed protocol. -/

@[expose] public section

namespace SubspaceClique

/-- The four natural codes of a protocol, in the order used by its serializer. -/
abbrev ProtocolCodes := ℕ × ℕ × ℕ × ℕ

/-- Read a mixed-radix word encoded as a natural number. -/
def tableDigit (base code index : ℕ) : ℕ := code / base ^ index % base

/-- Read the validity entry for a candidate label at one site. -/
def validDigit (L : ℕ) (codes : ProtocolCodes) (x a : ℕ) : ℕ :=
  tableDigit 2 codes.1 (x * L + a)

/-- Read the compatibility entry for two labeled sites. -/
def compatibleDigit (K L : ℕ) (codes : ProtocolCodes) (x y a b : ℕ) : ℕ :=
  tableDigit 2 codes.2.1 (((x * K + y) * L + a) * L + b)

/-- Read whether the two sites jointly expose a pair of colors. -/
def exposesDigit (r K : ℕ) (codes : ProtocolCodes) (x y i j : ℕ) : ℕ :=
  tableDigit 2 codes.2.2.1 (((x * K + y) * r + i) * r + j)

/-- Read the symbol decoded at one color from two labeled sites. -/
def decodedDigit (r K L A : ℕ) (codes : ProtocolCodes) (x y a b i : ℕ) : ℕ :=
  tableDigit A codes.2.2.2 ((((x * K + y) * L + a) * L + b) * r + i)

/-- Decode four row-major tables. Only the alphabet uses a radix other than two. -/
def decodeProtocol (r K L A : ℕ) (hA : 0 < A) (codes : ProtocolCodes) :
    PackedProtocol r K L A where
  valid x a := validDigit L codes x a == 1
  compatible x y a b := compatibleDigit K L codes x y a b == 1
  exposes x y i j := exposesDigit r K codes x y i j == 1
  decoded x y a b i := ⟨decodedDigit r K L A codes x y a b i, Nat.mod_lt _ hA⟩

end SubspaceClique
