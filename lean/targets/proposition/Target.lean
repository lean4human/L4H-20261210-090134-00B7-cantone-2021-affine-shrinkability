import Mathlib

universe u

def affineShrinkConvexGeometry {α : Type*} [DecidableEq α]
    (ground : Finset α) (closed : Finset α → Prop) : Prop :=
  closed ∅ ∧
    (∀ A, closed A → A ⊆ ground) ∧
    (∀ A B, closed A → closed B → closed (A ∩ B)) ∧
    (∀ A, closed A → A ≠ ground →
      ∃ x ∈ ground, x ∉ A ∧ closed (insert x A))

def affineShrinkFibre {E : Type*} (Z : Finset E) {n : ℕ}
    (project : E → Fin n) (b : Fin n) : Finset E :=
  Z.filter (fun z => project z = b)

def affineShrinkResolutionClosed {E : Type*} [DecidableEq E]
    (Z A : Finset E) {n : ℕ} (project : E → Fin n)
    (base : Finset (Fin n) → Prop) (fibres : Fin n → Finset E → Prop) : Prop :=
  let projected := A.image project
  base projected ∧
    (∀ b ∈ projected, fibres b (A ∩ affineShrinkFibre Z project b)) ∧
    (∀ b ∈ projected,
      (∀ B, base B → projected.erase b ⊆ B → b ∈ B) →
      affineShrinkFibre Z project b ⊆ A)

def affineShrinkable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (Z S : Finset E) : Prop :=
  1 < S.card ∧
    ∃ (n : ℕ) (project : E → Fin n) (base : Finset (Fin n) → Prop)
      (fibres : Fin n → Finset E → Prop),
      1 < n ∧
        affineShrinkConvexGeometry Finset.univ base ∧
        (∀ b, (affineShrinkFibre Z project b).Nonempty) ∧
        (∀ b, affineShrinkConvexGeometry (affineShrinkFibre Z project b) (fibres b)) ∧
        (∃ b, affineShrinkFibre Z project b = S) ∧
        (∀ A : Finset E, A ⊆ Z →
          ((∀ z ∈ Z, z ∈ convexHull ℝ (A : Set E) → z ∈ A) ↔
            affineShrinkResolutionClosed Z A project base fibres))

def affineShrinkMinimalSupport {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (Z : Finset E) (root : E) (support : Finset E) : Prop :=
  root ∈ Z ∧ support ⊆ Z ∧ root ∉ support ∧
    root ∈ convexHull ℝ (support : Set E) ∧
    (∀ D : Finset E, D ⊆ support → D ≠ support → root ∉ convexHull ℝ (D : Set E))

def wishpool_target_prop : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (Z S : Finset E), Z.Nonempty → S ⊆ Z →
    (affineShrinkable Z S ↔
      1 < S.card ∧ S.card < Z.card ∧
        (∀ r C, affineShrinkMinimalSupport Z r C → r ∈ S → C ⊆ S) ∧
        (∀ r C, affineShrinkMinimalSupport Z r C → r ∉ S → (C ∩ S).Nonempty →
          ∃ s : E, C ∩ S = {s} ∧
            ∀ t ∈ S, r ∈ convexHull ℝ ((insert t (C.erase s) : Finset E) : Set E)))
