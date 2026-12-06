module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace OeisA401089

noncomputable def root (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / (↑N : ℂ))

abbrev TenIdx : Type := Fin 5 × Bool

noncomputable def pentTerm (z : Fin 5 → ℂ) (p : TenIdx) : ℂ :=
  root 5 (2 * (p.1.val : ℤ)) * if p.2 then z p.1 else (z p.1)⁻¹

def IsFivePlusFive (z : Fin 5 → ℂ) : Prop :=
  ∃ (w₁ w₂ : ℂ) (e : Bool × Fin 5 ≃ TenIdx),
    (∀ k : Fin 5, pentTerm z (e (true, k)) = w₁ * root 5 (k.val : ℤ)) ∧
    (∀ k : Fin 5, pentTerm z (e (false, k)) = w₂ * root 5 (k.val : ℤ))

def IsFiveTwoCycles (z : Fin 5 → ℂ) : Prop :=
  ∃ τ : TenIdx → TenIdx,
    (∀ p, τ p ≠ p) ∧ (∀ p, τ (τ p) = p) ∧ (∀ p, pentTerm z (τ p) + pentTerm z p = 0)

def shiftTuple (k : Fin 5) (r : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun j => r (j + k)

def sporadicAsymPos : List (Fin 5 → ℕ) :=
  [![4,12,22,22,12],
   ![6,6,16,22,16],
   ![6,6,15,20,15],
   ![10,12,15,15,12],
   ![2,2,12,16,12],
   ![2,4,6,6,4]]

def sporadicThreePos : List (Fin 5 → ℕ) :=
  [![6,6,10,12,10],
   ![6,12,20,20,12],
   ![9,13,19,19,13],
   ![6,10,15,15,10],
   ![10,10,15,18,15],
   ![1,1,7,9,7],
   ![1,1,17,27,17],
   ![3,7,11,11,7]]

def sporadicThreeZero : List (Fin 5 → ℕ) :=
  [![6,10,20,24,15],
   ![24,20,10,6,15],
   ![10,12,18,20,15],
   ![20,18,12,10,15]]

theorem pentagonal_ten_term_classification {N : ℕ} (hN : 0 < N) {z : Fin 5 → ℂ}
    (hzpow : ∀ j : Fin 5, (z j) ^ N = 1)
    (hzne : ∀ j : Fin 5, z j ≠ 1 ∧ z j ≠ -1)
    (hsum : ∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) * (z j + (z j)⁻¹) = 0) :
    IsFivePlusFive z ∨ IsFiveTwoCycles z ∨
    (∃ k : Fin 5, ∃ g ∈ sporadicAsymPos,
      (∀ j, z j + (z j)⁻¹ =
        root 60 (shiftTuple k g j : ℤ) + (root 60 (shiftTuple k g j : ℤ))⁻¹) ∨
      (∀ j, z j + (z j)⁻¹ =
        root 60 ((30 - shiftTuple k g j : ℕ) : ℤ) +
          (root 60 ((30 - shiftTuple k g j : ℕ) : ℤ))⁻¹)) ∨
    (∃ k : Fin 5, ∃ g ∈ sporadicThreePos,
      (∀ j, z j + (z j)⁻¹ =
        root 60 (shiftTuple k g j : ℤ) + (root 60 (shiftTuple k g j : ℤ))⁻¹) ∨
      (∀ j, z j + (z j)⁻¹ =
        root 60 ((30 - shiftTuple k g j : ℕ) : ℤ) +
          (root 60 ((30 - shiftTuple k g j : ℕ) : ℤ))⁻¹)) ∨
    (∃ k : Fin 5, ∃ g ∈ sporadicThreeZero,
      ∀ j, z j + (z j)⁻¹ =
        root 60 (shiftTuple k g j : ℤ) + (root 60 (shiftTuple k g j : ℤ))⁻¹) := by
  sorry

def IsSupportTuple (n : ℕ) (d : Fin 5 → ℕ) : Prop :=
  (∀ j : Fin 5, 1 ≤ d j ∧ d j ≤ 5 * n - 1 ∧ d j % 2 = d 0 % 2) ∧
  (∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
    (root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹) = 0) ∧
  0 < ∑ j : Fin 5, Real.cos (Real.pi * (d j : ℝ) / (5 * (n : ℝ)))

def InPentagonDisk (n : ℕ) (d : Fin 5 → ℕ) : Prop :=
  ∀ j : Fin 5,
    2 * n ≤ d j + d (j + 1) ∧ d j ≤ d (j + 1) + 2 * n ∧
    d (j + 1) ≤ d j + 2 * n ∧ d j + d (j + 1) ≤ 8 * n

def diamTuple (m : ℕ) (s : ℤ) : Fin 5 → ℕ :=
  fun j =>
    let e : ℤ := ![5 * (m : ℤ), -5 * (m : ℤ) + s, 3 * (m : ℤ) - s, -(m : ℤ) - s, 3 * (m : ℤ) + s] j
    let r := (e % (20 * (m : ℤ))).toNat
    if r ≤ 10 * m then r else 20 * m - r

noncomputable def regularNGonVertex (m : ℕ) (k : Fin m) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑(k : ℕ) : ℂ) / (↑m : ℂ))

def IsBoundedRegularPentagon (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

noncomputable def a401089 (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedRegularPentagon (5 * n) P}

def regularNGonLine (m : ℕ) (i j : Fin m) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ,
    z = ((1 - t : ℝ) : ℂ) * regularNGonVertex m i + (t : ℂ) * regularNGonVertex m j}

def IsExtendedRegularPentagon (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆ regularNGonLine m i j

noncomputable def extendedPentagonCount (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsExtendedRegularPentagon (5 * n) P}

def IsBoundedRegularPentagram (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 2) % 5)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

noncomputable def boundedPentagramCount (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedRegularPentagram (5 * n) P}

noncomputable def similarityMap (a b : ℂ) (conjFlag : Bool) (z : ℂ) : ℂ :=
  a * (if conjFlag then starRingEnd ℂ z else z) + b

def IsBoundedRegularPentagonIn (m : ℕ) (f : ℂ → ℂ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆
        segment ℝ (f (regularNGonVertex m i)) (f (regularNGonVertex m j))

theorem boundedRegularPentagon_empty_of_not_dvd {m : ℕ} (h5 : ¬ 5 ∣ m) (P : Finset ℂ) :
    ¬ IsBoundedRegularPentagon m P ∧
    ¬ IsExtendedRegularPentagon m P ∧
    ¬ IsBoundedRegularPentagram m P := by
  sorry

theorem boundedRegularPentagon_similarity_invariant (m : ℕ) {a b : ℂ} (ha : a ≠ 0)
    (conjFlag : Bool) :
    Set.ncard {P : Finset ℂ | IsBoundedRegularPentagonIn m (similarityMap a b conjFlag) P} =
      Set.ncard {P : Finset ℂ | IsBoundedRegularPentagon m P} := by
  sorry

theorem oeis_a401089 :
    ∀ n : ℕ, 1 ≤ n →
      a401089 n =
        if n % 2 = 1 then n * (3 * n + 1) / 2
        else if n % 6 = 0 then
          if n % 12 = 0 then 4 * n ^ 2 + 45 * n else 4 * n ^ 2 + 25 * n
        else 4 * n ^ 2 := by
  sorry

theorem a401089_decomposition_and_recurrence :
    (∀ n : ℕ, 1 ≤ n →
      a401089 n =
        n * ((3 * n + 1) / 2) +
        (if n % 2 = 0 then 5 * n ^ 2 / 2 else 0) +
        (if n % 12 = 0 then 45 * n else if n % 6 = 0 then 25 * n else 0)) ∧
    (∀ n : ℕ, 1 ≤ n →
      a401089 (n + 24) + a401089 n =
        2 * a401089 (n + 12) + (if n % 2 = 1 then 432 else 1152) ∧
      a401089 (n + 36) + 3 * a401089 (n + 12) = 3 * a401089 (n + 24) + a401089 n) ∧
    (∀ n : ℕ, 6 ≤ n → n % 2 = 0 →
      IsSupportTuple n (diamTuple (n / 2) 2) ∧
      InPentagonDisk n (diamTuple (n / 2) 2) ∧
      ∀ k : Fin 5, shiftTuple k (fun j => diamTuple (n / 2) 2 (-j)) ≠
        diamTuple (n / 2) 2) := by
  sorry

theorem extendedPentagonCount_eq :
    ∀ n : ℕ, 1 ≤ n →
      extendedPentagonCount n =
        if n % 2 = 1 then n * (5 * n - 1) / 2
        else if n % 6 = 0 then 15 * n ^ 2 + 34 * n
        else if n % 4 = 2 then 15 * n ^ 2 - 16 * n
        else 15 * n ^ 2 - 36 * n := by
  sorry

theorem boundedPentagramCount_eq :
    ∀ n : ℕ, 1 ≤ n →
      boundedPentagramCount n =
        if n % 2 = 1 then n * (n + 1) / 2
        else if n % 6 = 0 then
          if n % 12 = 0 then n ^ 2 / 2 + 25 * n else n ^ 2 / 2 + 15 * n
        else n ^ 2 / 2 := by
  sorry

end OeisA401089

end
