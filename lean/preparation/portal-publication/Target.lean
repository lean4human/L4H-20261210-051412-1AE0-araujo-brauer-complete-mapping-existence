import Mathlib

noncomputable def BrauerMappingProblem.blockSize {n : ℕ}
    (p : Setoid (Bool × Fin n)) (x : Bool × Fin n) : ℕ :=
  Nat.card {y : Bool × Fin n // p.r x y}

def BrauerMappingProblem.IsBrauer {n : ℕ} (p : Setoid (Bool × Fin n)) : Prop :=
  ∀ x : Bool × Fin n, BrauerMappingProblem.blockSize p x = 2

def BrauerMappingProblem.IsPartialBrauer {n : ℕ} (p : Setoid (Bool × Fin n)) : Prop :=
  ∀ x : Bool × Fin n, BrauerMappingProblem.blockSize p x ≤ 2

def BrauerMappingProblem.firstRowEmbedding {n : ℕ} (x : Bool × Fin n) : Fin 3 × Fin n :=
  (if x.1 then 1 else 0, x.2)

def BrauerMappingProblem.secondRowEmbedding {n : ℕ} (x : Bool × Fin n) : Fin 3 × Fin n :=
  (if x.1 then 2 else 1, x.2)

def BrauerMappingProblem.outerRowEmbedding {n : ℕ} (x : Bool × Fin n) : Fin 3 × Fin n :=
  (if x.1 then 2 else 0, x.2)

def BrauerMappingProblem.productEdge {n : ℕ} (p q : Setoid (Bool × Fin n))
    (u v : Fin 3 × Fin n) : Prop :=
  (∃ x y : Bool × Fin n,
    BrauerMappingProblem.firstRowEmbedding x = u ∧
    BrauerMappingProblem.firstRowEmbedding y = v ∧ p.r x y) ∨
  (∃ x y : Bool × Fin n,
    BrauerMappingProblem.secondRowEmbedding x = u ∧
    BrauerMappingProblem.secondRowEmbedding y = v ∧ q.r x y)

/-- Glue the middle rows and read connectivity on the two outer rows. -/
abbrev BrauerMappingProblem.partitionProduct {n : ℕ} (p q : Setoid (Bool × Fin n)) :
    Setoid (Bool × Fin n) :=
  Setoid.comap BrauerMappingProblem.outerRowEmbedding
    (Relation.EqvGen.setoid (BrauerMappingProblem.productEdge p q))

/-- The complete mapping and its orthomorphism are both bijections of the diagram set. -/
def BrauerMappingProblem.HasCompleteMapping {n : ℕ}
    (allowed : Setoid (Bool × Fin n) → Prop) : Prop :=
  ∃ α θ : Subtype allowed → Subtype allowed,
    Function.Bijective α ∧ Function.Bijective θ ∧
    ∀ x : Subtype allowed,
      (θ x).val = BrauerMappingProblem.partitionProduct x.val (α x).val

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (BrauerMappingProblem.HasCompleteMapping (BrauerMappingProblem.IsBrauer (n := n)) ↔
      (n = 1 ∨ 4 ≤ n)) ∧
    (BrauerMappingProblem.HasCompleteMapping (BrauerMappingProblem.IsPartialBrauer (n := n)) ↔
      (n = 1 ∨ 4 ≤ n))
