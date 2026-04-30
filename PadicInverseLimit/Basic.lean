import Mathlib

variable (p : ℕ) [hp : Fact p.Prime]

namespace PadicInverseLimit

-- Define p-adic integers with a subring type.
-- This is easier to work with than the sutype definition.
def PadicInvLimSubring : Subring (∀ n : ℕ, ZMod (p ^ n)) where
  carrier := {s | ∀ m n : ℕ, (h : m ≤ n) →
  ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) (s n) = s m}
  mul_mem' := by
    sorry
  one_mem' := by
    sorry
  add_mem' := by
    sorry
  zero_mem' := by
    sorry
  neg_mem' := by
    sorry

-- Define p-adic integers as a type by coercion
def PadicInvLim : Type :=
  ↥(PadicInvLimSubring p)

instance : CommRing (PadicInvLim p) :=
  (PadicInvLimSubring p).toCommRing


#check PadicInvLim


-- Projection to the finite groups
def proj (n : ℕ) : PadicInvLim p →+* ZMod (p ^ n) :=
  sorry

-- Embedding of the integers
def fromInt : ℤ →+* PadicInvLim p :=
  sorry

-- Next: define the from and into function to ℤ_[p] in Mathlib



-- Aternatively define using subtypes
-- def PadicInvLimInt := {s : ∀ n : ℕ, ZMod (p^n) // ∀ m n : ℕ, m <= n -> s m = (s n).cast}

-- instance : Zero (PadicInvLimInt p) where
--   zero :=
--     let s (n : ℕ) : ZMod (p^n) := 0
--     let h (m n : ℕ) (h0 : m <= n) : s m = (s n).cast := by
--       simp [s]
--     ⟨s, h⟩

-- instance : One (PadicInvLimInt p) where
--   one :=
--     let s (n : ℕ) : ZMod (p^n) := 1
--     let h (m n : ℕ) (h0 : m ≤ n) : s m = (s n).cast := by
--       simp only [s]
--       exact (ZMod.castHom (pow_dvd_pow p h0) (ZMod (p^m))).map_one.symm
--     ⟨s, h⟩

-- def add (a b : PadicInvLimInt p) : PadicInvLimInt p :=
--   let ⟨s1, h1⟩ := a
--   let ⟨s2, h2⟩ := b
--   let s (n : ℕ) : ZMod (p^n) := (s1 n) + (s2 n)
--   let h : ∀ m : ℕ, ∀ n : ℕ, m <= n -> s m = (s n).cast := by
--     intro m n hl
--     unfold s
--     have h11 := h1 m n hl
--     have h22 := h2 m n hl
--     rw [h11]
--     rw [h22]
--     rw [ZMod.cast_add]
--     exact Nat.pow_dvd_pow p hl
--   ⟨s, h⟩

-- instance : Add (PadicInvLimInt p) := ⟨add p⟩

end PadicInverseLimit
