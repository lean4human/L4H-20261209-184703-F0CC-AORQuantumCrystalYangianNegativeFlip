import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Interval.Finset.Nat

/-- Plane partitions are finite lower sets in the product order on three coordinates. -/
abbrev QuantumCrystal.PlanePartition : Type :=
  {s : Finset (ℕ × ℕ × ℕ) // IsLowerSet (s : Set (ℕ × ℕ × ℕ))}

def QuantumCrystal.boxCount (Λ : QuantumCrystal.PlanePartition) : ℕ := Λ.1.card

/-- A box is removable precisely when no different box lies above it. -/
def QuantumCrystal.removableCount (Λ : QuantumCrystal.PlanePartition) : ℕ :=
  (Λ.1.filter fun p => ∀ q ∈ Λ.1, p ≤ q → q = p).card

abbrev QuantumCrystal.State : Type := QuantumCrystal.PlanePartition →₀ ℂ

def QuantumCrystal.IsGrade (n : ℕ) (u : QuantumCrystal.State) : Prop :=
  ∀ Λ ∈ u.support, QuantumCrystal.boxCount Λ = n

/-- The negative-flip potential of (2b) counts removable boxes on each basis state. -/
noncomputable def QuantumCrystal.potentialMinus :
    QuantumCrystal.State →ₗ[ℂ] QuantumCrystal.State :=
  Finsupp.linearCombination ℂ
    (fun Λ => Finsupp.single Λ (QuantumCrystal.removableCount Λ : ℂ))

private def QuantumCrystal.row : QuantumCrystal.PlanePartition :=
  ⟨{(0, 0, 0), (1, 0, 0), (2, 0, 0)}, by
    intro p q hqp hp
    have lower : ∀ p ∈ ({(0, 0, 0), (1, 0, 0), (2, 0, 0)} :
        Finset (ℕ × ℕ × ℕ)), Finset.Iic p ⊆
          {(0, 0, 0), (1, 0, 0), (2, 0, 0)} := by decide
    exact lower p hp (Finset.mem_Iic.mpr hqp)⟩

private def QuantumCrystal.hook : QuantumCrystal.PlanePartition :=
  ⟨{(0, 0, 0), (1, 0, 0), (0, 1, 0)}, by
    intro p q hqp hp
    have lower : ∀ p ∈ ({(0, 0, 0), (1, 0, 0), (0, 1, 0)} :
        Finset (ℕ × ℕ × ℕ)), Finset.Iic p ⊆
          {(0, 0, 0), (1, 0, 0), (0, 1, 0)} := by decide
    exact lower p hp (Finset.mem_Iic.mpr hqp)⟩

private def QuantumCrystal.column : QuantumCrystal.PlanePartition :=
  ⟨{(0, 0, 0), (0, 1, 0), (0, 2, 0)}, by
    intro p q hqp hp
    have lower : ∀ p ∈ ({(0, 0, 0), (0, 1, 0), (0, 2, 0)} :
        Finset (ℕ × ℕ × ℕ)), Finset.Iic p ⊆
          {(0, 0, 0), (0, 1, 0), (0, 2, 0)} := by decide
    exact lower p hp (Finset.mem_Iic.mpr hqp)⟩

/-- The single-layer identity-class state of S₃: the coefficients 1, 2, 1 are χ_λ
on the identity class in (A13), as in (46) and Appendix C of arXiv:2005.09103v2. -/
noncomputable def QuantumCrystal.bosonicIdentityThree : QuantumCrystal.State :=
  Finsupp.single QuantumCrystal.row 1 + 2 • Finsupp.single QuantumCrystal.hook 1 +
    Finsupp.single QuantumCrystal.column 1

/-- The grade and eigenvector consequences of (49)--(50), and the conjectured finite
linear combination for the negative-flip potential, restricted to the identity-class state. -/
def wishpool_target_prop : Prop :=
  ∃ (e f φ : ℕ → QuantumCrystal.State →ₗ[ℂ] QuantumCrystal.State)
    (a b c : ℕ →₀ ℂ),
    (∀ j, QuantumCrystal.IsGrade 4 (e j QuantumCrystal.bosonicIdentityThree)) ∧
    (∀ j, QuantumCrystal.IsGrade 2 (f j QuantumCrystal.bosonicIdentityThree)) ∧
    (∀ j, ∃ t : ℂ,
      φ j QuantumCrystal.bosonicIdentityThree = t • QuantumCrystal.bosonicIdentityThree) ∧
    QuantumCrystal.potentialMinus QuantumCrystal.bosonicIdentityThree =
      (a.sum fun j x => x • e j QuantumCrystal.bosonicIdentityThree) +
      (b.sum fun j x => x • f j QuantumCrystal.bosonicIdentityThree) +
      (c.sum fun j x => x • φ j QuantumCrystal.bosonicIdentityThree)
