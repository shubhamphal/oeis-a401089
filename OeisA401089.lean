module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Regular Pentagons Bounded by the Sides and Diagonals of a Regular Polygon (OEIS A401089)

We prove the conjecture of Pietro Tiaraju Giavarina dos Santos on OEIS A401089: for every `n ≥ 1`,
the count `a401089 n` of regular pentagons bounded by the sides and diagonals of a regular `5n`-gon
equals `n * (3 * n + 1) / 2` for odd `n`, `4 * n ^ 2` for `n ≡ 2, 4, 8, 10 (mod 12)`,
`4 * n ^ 2 + 25 * n` for `n ≡ 6 (mod 12)`, and `4 * n ^ 2 + 45 * n` for `n ≡ 0 (mod 12)`
(`oeis_a401089`). We establish the universal ten-term pentagonal cyclotomic vanishing-sum
classification (`pentagonal_ten_term_classification`), nonexistence for `¬ 5 ∣ m`
(`boundedRegularPentagon_empty_of_not_dvd`), Euclidean similarity invariance
(`boundedRegularPentagon_similarity_invariant`), the three-family geometric decomposition,
order-36 linear recurrence, and chirality (`a401089_decomposition_and_recurrence`), and the exact
mod-12 companion formulas for extended chord lines (`extendedPentagonCount_eq`) and bounded regular
pentagrams (`boundedPentagramCount_eq`).
-/

@[expose] public section

namespace OeisA401089

section

open Finset
open Real (pi_pos cos sin sqrt cos_neg cos_add cos_sub cos_pi_div_two cos_pi_sub cos_two_pi_sub
  cos_pos_of_mem_Ioo sin_neg strictAntiOn_cos sq_sqrt sqrt_pos)
open Complex (norm_conj re_ofReal_mul I exp ofReal_re ofReal_im ofReal_ne_zero mul_re add_re
  zero_re I_ne_zero conj_ofReal norm_real real_smul mul_conj normSq_apply)
open Matrix (cons_val_zero cons_val_one)
open Polynomial (X C aeval cyclotomic aeval_X IsRoot coeff_C_mul coeff_X_pow finsetSum_coeff)
open Function (Injective Bijective Involutive iterate_succ_apply' iterate_add_apply iterate_one
  iterate_zero)
open CharP (cast_eq_zero)
open Bool (false_eq_true)
open Fin (ext_iff isValue reduceAdd reduceFinMk val_zero val_one val_two val_add val_sub val_mul
  val_ne_of_ne sum_univ_five zero_eta mk_one)
open Set (InjOn)
open Nat (cast_one cast_ne_zero cast_pow Coprime mod_lt mod_add_div mod_eq_of_lt
  add_mul_mod_self_left add_mod_right mul_mod div_lt_of_lt_mul sub_le cast_ofNat prime_two
  prime_three eq_of_mul_eq_mul_left card_Icc reduceMul reduceMod reduceEqDiff)
open Int (emod_nonneg emod_lt_of_pos emod_add_mul_ediv emod_eq_of_lt add_mul_emod_self_right
  toNat_of_nonneg)
open List (not_mem_nil mem_toFinset cons_append nil_append map_append map_nil)
open Fintype (sum_prod_type sum_bool sum_equiv sum_bijective prod_bool)
open Equiv (addLeft addRight coe_addRight ofBijective)
private abbrev cJ : ℂ →+* ℂ := starRingEnd ℂ
private noncomputable abbrev rp : ℝ := Real.pi

/-- Standard complex root of unity `exp(2πi k / N)`. -/
noncomputable def root (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / (↑N : ℂ))
private lemma r_0 (N : ℕ) : root N 0 = 1 := by
 simp [root]
private lemma r_ad (N : ℕ) (a b : ℤ) : root N (a + b) = root N a * root N b := by
 unfold root
 rw [← Complex.exp_add]; congr 1; push_cast; ring1
private lemma r_sb (N : ℕ) (a b : ℤ) : root N (a - b) = root N a / root N b := by
 unfold root
 rw [← Complex.exp_sub]; congr 1; push_cast; ring1
private lemma r_ng (N : ℕ) (a : ℤ) : root N (-a) = (root N a)⁻¹ := by
 unfold root
 rw [← Complex.exp_neg]; congr 1; push_cast; ring1
private lemma r_zp (N : ℕ) (a m : ℤ) : (root N a) ^ m = root N (a * m) := by
 unfold root
 rw [← Complex.exp_int_mul]; congr 1; push_cast; ring1
private lemma r_pw (N : ℕ) (a : ℤ) (m : ℕ) : (root N a) ^ m = root N (a * (m : ℤ)) := by
 simpa using r_zp N a (m : ℤ)
private lemma r_ps {N : ℕ} (hN : N ≠ 0) (a : ℤ) : (root N a) ^ N = 1 := by
 rw [r_pw]
 unfold root
 have hNc : (↑N : ℂ) ≠ 0 := cast_ne_zero.mpr hN; have h : 2 * ↑rp * I * ↑(a * (N : ℤ)) / (↑N : ℂ) =
     ↑a * (2 * ↑rp * I) := by
   push_cast; field_simp
 rw [h, Complex.exp_int_mul_two_pi_mul_I]
private lemma r_n0 (N : ℕ) (a : ℤ) : root N a ≠ 0 :=
 Complex.exp_ne_zero _
private lemma r_nm (N : ℕ) (a : ℤ) : ‖root N a‖ = 1 := by
 unfold root
 have heq : 2 * ↑rp * I * (↑a : ℂ) / (↑N : ℂ) = ↑(2 * rp * (a : ℝ) / (N : ℝ)) * I := by
   push_cast; ring1
 rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
private lemma r_cj (N : ℕ) (a : ℤ) : cJ (root N a) = root N (-a) := by
 unfold root
 set θ : ℝ := 2 * rp * (a : ℝ) / (N : ℝ)
 have h1 : 2 * ↑rp * I * (↑a : ℂ) / (↑N : ℂ) = (↑θ : ℂ) * I := by
   dsimp [θ]; push_cast; ring1
 have h2 : 2 * ↑rp * I * (↑(-a) : ℂ) / (↑N : ℂ) = -((↑θ : ℂ) * I) := by
   dsimp [θ]; push_cast; ring1
 rw [h1, h2, ← Complex.exp_conj]; congr 1; simp [conj_ofReal]
private lemma rt1 {N : ℕ} (hN : 0 < N) (a : ℤ) :
   root N a = 1 ↔ (N : ℤ) ∣ a := by
 unfold root
 rw [Complex.exp_eq_one_iff]; have hNc : (↑N : ℂ) ≠ 0 := cast_ne_zero.mpr hN.ne'
 have hpi : (2 * ↑rp * I : ℂ) ≠ 0 := by
   apply mul_ne_zero
   · apply mul_ne_zero two_ne_zero
     exact ofReal_ne_zero.mpr Real.pi_ne_zero
   · exact I_ne_zero
 constructor
 · rintro ⟨m, hm⟩
   refine ⟨m, ?_⟩
   have h1 : 2 * ↑rp * I * (↑a : ℂ) = 2 * ↑rp * I * ((↑N : ℂ) * (↑m : ℂ)) := by
     have := (div_eq_iff hNc).mp hm; linear_combination this
   have h2 : (↑a : ℂ) = ↑((N : ℤ) * m) := by
     push_cast; exact mul_left_cancel₀ hpi h1
   exact_mod_cast h2
 · rintro ⟨m, rfl⟩
   refine ⟨m, ?_⟩
   push_cast; field_simp
private lemma rt_e {N : ℕ} (hN : 0 < N) (a b : ℤ) :
   root N a = root N b ↔ (N : ℤ) ∣ a - b := by
 rw [← div_eq_one_iff_eq (r_n0 N b), ← r_sb, rt1 hN]
private lemma k4 {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a % (N : ℤ) = b % (N : ℤ)) :
   root N a = root N b := by
 rw [rt_e hN]; exact Int.ModEq.dvd (Int.ModEq.symm h)
private lemma rml {c : ℕ} (hc : c ≠ 0) (N : ℕ) (a : ℤ) :
   root (c * N) ((c : ℤ) * a) = root N a := by
 unfold root
 have hcc : (↑c : ℂ) ≠ 0 := cast_ne_zero.mpr hc; congr 1; push_cast; field_simp
private lemma r_mr {c : ℕ} (hc : c ≠ 0) (N : ℕ) (a : ℤ) :
   root (N * c) (a * (c : ℤ)) = root N a := by
 rw [mul_comm N c, mul_comm a (c : ℤ)]; exact rml hc N a
private lemma k5 {M : ℕ} (hM : 0 < M) : root (2 * M) (M : ℤ) = -1 := by
 have h : root (2 * M) (M : ℤ) = root 2 1 := by
   simpa [mul_comm] using rml hM.ne' 2 1
 rw [h]
 unfold root
 have heq : 2 * ↑rp * I * (↑(1 : ℤ) : ℂ) / (↑(2 : ℕ) : ℂ) = ↑rp * I := by
   push_cast; ring1
 rw [heq, Complex.exp_pi_mul_I]
private lemma r_ah {M : ℕ} (hM : 0 < M) (a : ℤ) :
   root (2 * M) (a + (M : ℤ)) = -root (2 * M) a := by
 rw [r_ad, k5 hM, mul_neg_one]
private lemma k6 {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (root N 1) N := by
 have h : root N 1 = exp (2 * ↑rp * I / (↑N : ℂ)) := by
   unfold root; congr 1; push_cast; ring1
 rw [h]; exact Complex.isPrimitiveRoot_exp N hN.ne'
private lemma gsr {p : ℕ} (hp : p.Prime) :
   ∑ t ∈ range p, root p (t : ℤ) = 0 := by
 have aB : (∑ t ∈ range p, (root p 1) ^ t) * (root p 1 - 1) =
     (root p 1) ^ p - 1 := geom_sum_mul (root p 1) p
 rw [r_ps hp.ne_zero, sub_self] at aB; have hne : root p 1 - 1 ≠ 0 := by
   intro heq
   have h1 : root p 1 = 1 := sub_eq_zero.mp heq; rw [rt1 hp.pos] at h1; have hp2 := hp.two_le
   have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h1; omega
 have h0 : ∑ t ∈ range p, (root p 1) ^ t = 0 := (mul_eq_zero.mp aB).resolve_right hne; rw [← h0]
 refine sum_congr rfl fun t _ => ?_
 rw [r_pw, one_mul]
private lemma f8 {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) :
   ∃ k ∈ range N, z = root N (k : ℤ) := by
 have eX := k6 hN; have hinst : NeZero N := ⟨hN.ne'⟩
 obtain ⟨k, hk, heq⟩ := eX.eq_pow_of_pow_eq_one hz
 refine ⟨k, mem_range.mpr hk, ?_⟩
 rw [← heq, r_pw, one_mul]
private lemma b5 {N : ℕ} (hN : 0 < N) (P : Polynomial ℚ)
   (hP : aeval (root N 1) P = 0) {K : ℕ} (hK : Coprime K N) :
   aeval ((root N 1) ^ K) P = 0 := by
 have eX : IsPrimitiveRoot (root N 1) N := k6 hN; have hirr : Irreducible (cyclotomic N ℚ) :=
   cyclotomic.irreducible_rat hN
 have kH : minpoly ℚ (root N 1) = cyclotomic N ℚ :=
   (Polynomial.cyclotomic_eq_minpoly_rat eX hN).symm
 have c8 : cyclotomic N ℚ ∣ P := by
   rw [← kH]; exact minpoly.dvd ℚ (root N 1) hP
 obtain ⟨Q, rfl⟩ := c8; rw [map_mul]
 have nE : IsPrimitiveRoot ((root N 1) ^ K) N := eX.pow_of_coprime K hK
 have mY : aeval ((root N 1) ^ K) (cyclotomic N ℚ) = 0 := by
   rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
   exact nE.isRoot_cyclotomic hN
 rw [mY, zero_mul]
private lemma ecu {A M k : ℕ} (hcop : Coprime A M) (hk : Coprime k A) :
   ∃ K : ℕ, K ≡ k [MOD A] ∧ K ≡ 1 [MOD M] ∧ Coprime K (A * M) := by
 let crt := Nat.chineseRemainder hcop k 1
 refine ⟨crt.val, crt.property.1, crt.property.2, ?_⟩
 rw [Nat.coprime_mul_iff_right]
 refine ⟨?_, ?_⟩
 · rw [Coprime, Nat.ModEq.gcd_eq crt.property.1]
   exact hk.gcd_eq_one
 · rw [Coprime, Nat.ModEq.gcd_eq crt.property.2]
   exact (Nat.coprime_one_left M).gcd_eq_one
private lemma j5 {ι : Type*} (S : Finset ι) {p a M : ℕ}
   (hp : p.Prime) (ha : 1 ≤ a) (hM : 0 < M) (hcop : Coprime p M) (r b : ι → ℤ)
   (hsum : ∑ i ∈ S, root (p ^ a) (r i) * root M (b i) = 0) :
   ∀ r₀ t : ℤ, (∑ i ∈ S with (p ^ a : ℤ) ∣ r i - (r₀ + t * (p ^ (a - 1) : ℤ)), root M (b i)) =
     ∑ i ∈ S with (p ^ a : ℤ) ∣ r i - r₀, root M (b i) := by
 set A := p ^ a; set B := p ^ (a - 1)
 have bN : A = B * p := by dsimp [A, B]; rw [← pow_succ]; congr 1; omega
 have dG : 0 < B := pow_pos hp.pos _; have BC : 0 < A := pow_pos hp.pos _
 let fib : ℤ → ℂ := fun z => ∑ i ∈ S with (A : ℤ) ∣ r i - z, root M (b i)
 have eU : ∀ x y : ℤ, (A : ℤ) ∣ x - y → fib x = fib y := fun x y hxy =>
   sum_congr (by ext i; simp only [mem_filter]; exact and_congr_right fun _ =>
     ⟨fun h => by simpa using dvd_add h hxy, fun h => by simpa using dvd_sub h hxy⟩) fun _ _ => rfl
 let cPoly : ℕ → Polynomial ℚ := fun j =>
   ∑ i ∈ S with (A : ℤ) ∣ r i - (j : ℤ), X ^ (b i % (M : ℤ)).toNat
 have jN : ∀ j, aeval (root M 1) (cPoly j) = fib j := fun j => by
   simp only [cPoly, fib, map_sum, map_pow, aeval_X]
   refine sum_congr rfl fun i _ => ?_
   rw [r_pw, one_mul]; refine (k4 hM ?_).symm
   rw [toNat_of_nonneg (emod_nonneg _ (by positivity)), Int.emod_emod]
 have gZ : ∑ j ∈ range A, fib j * (root A 1) ^ j = 0 := by
   simp only [fib, sum_mul, sum_filter, ite_mul, zero_mul]
   rw [sum_comm]; refine (sum_congr rfl fun i _ => ?_).trans hsum
   set j0 := (r i % (A : ℤ)).toNat
   have hjc : (j0 : ℤ) = r i % (A : ℤ) := toNat_of_nonneg (emod_nonneg _ (by positivity))
   have hlt : r i % (A : ℤ) < (A : ℤ) := emod_lt_of_pos _ (by positivity)
   have hd0 : (A : ℤ) ∣ r i - j0 :=
     ⟨r i / A, by rw [hjc]; linarith [emod_add_mul_ediv (r i) (A : ℤ)]⟩
   rw [sum_eq_single j0]
   · rw [if_pos hd0, r_pw, one_mul, mul_comm, (rt_e BC _ _).mpr hd0]
   · intro j hj hne; refine if_neg fun hd => hne ?_
     have hjlt := mem_range.mp hj
     have := Int.eq_zero_of_abs_lt_dvd (by simpa using dvd_sub hd hd0 : (A : ℤ) ∣ j0 - j)
       (abs_lt.mpr ⟨by omega, by omega⟩); omega
   · exact fun h => absurd (mem_range.mpr (by omega)) h
 have hgal : ∀ k : ℕ, Coprime k A →
     ∑ j ∈ range A, fib j * ((root A 1) ^ k) ^ j = 0 := fun k hk => by
   let P : Polynomial ℚ := ∑ j ∈ range A, (cPoly j).comp (X ^ A) * X ^ (M * j)
   have aF : ∀ u : ℕ, aeval ((root (A * M) 1) ^ u) P =
       ∑ j ∈ range A, aeval ((root M 1) ^ u) (cPoly j) * ((root A 1) ^ u) ^ j := fun u => by
     have hA1 : ((root (A * M) 1) ^ u) ^ A = (root M 1) ^ u := by
       rw [← pow_mul, mul_comm u, pow_mul, r_pw, one_mul]; congr 1; simpa using rml BC.ne' M 1
     have hM1 : ∀ j, ((root (A * M) 1) ^ u) ^ (M * j) = ((root A 1) ^ u) ^ j := fun j => by
       rw [← pow_mul, show u * (M * j) = M * (u * j) by ring1, pow_mul, r_pw, one_mul, mul_comm A M,
                                                         show root (M * A) (M : ℤ) =
         root A 1 by simpa using rml hM.ne' A 1, pow_mul]
     simp only [P, map_sum, map_mul, Polynomial.aeval_comp, map_pow, aeval_X, hA1, hM1]
   have hP0 : aeval (root (A * M) 1) P = 0 := by
     have h1 := aF 1; simp only [pow_one, jN] at h1; exact h1.trans gZ
   obtain ⟨u, huA, huM, hucop⟩ := ecu (hcop.pow_left a) hk
   have hu0 := b5 (Nat.mul_pos BC hM) P hP0 hucop; rw [aF u] at hu0
   have hMu : (root M 1) ^ u = root M 1 := by
     rw [r_pw, one_mul]; exact k4 hM (by exact_mod_cast huM)
   have hAu : (root A 1) ^ u = (root A 1) ^ k := by
     rw [r_pw, r_pw, one_mul, one_mul]; exact k4 BC (by exact_mod_cast huA)
   simpa only [hMu, hAu, jN] using hu0
 have nZ : cyclotomic A ℂ ∣
     ∑ j ∈ range A, C (fib j) * X ^ j := by
   rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (k6 BC)]
   refine prod_dvd_of_coprime (fun z _ w _ hne =>
     Polynomial.pairwise_coprime_X_sub_C (fun a b : ℂ => id) hne) fun z hz =>
     Polynomial.dvd_iff_isRoot.mpr ?_
   rw [mem_primitiveRoots BC] at hz; obtain ⟨k, _, rfl⟩ := f8 BC hz.pow_eq_one
   rw [← one_mul (k : ℤ), ← r_pw] at hz ⊢
   have hk : Coprime k A := ((k6 BC).pow_iff_coprime BC k).mp hz
   simpa [IsRoot, Polynomial.eval_finsetSum] using hgal k hk
 set R : Polynomial ℂ := ∑ j ∈ range (B * (p - 1)),
   C (fib j - fib ((j % B + B * (p - 1) : ℕ) : ℤ)) * X ^ j
 have hPhi : cyclotomic A ℂ = ∑ s ∈ range p, X ^ (B * s) := by
   have h1 := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℂ) (n := a - 1) hp
   rw [show a - 1 + 1 = a by omega] at h1
   simpa only [A, B, pow_mul] using h1
 have aB : (∑ j ∈ range A, C (fib j) * X ^ j) - R =
     (∑ r ∈ range B, C (fib ((r + B * (p - 1) : ℕ) : ℤ)) * X ^ r) * cyclotomic A ℂ := by
   ext n; simp only [R, hPhi, Polynomial.coeff_sub, sum_mul, mul_sum, mul_assoc,
     ← pow_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
     mul_ite, mul_one, mul_zero]
   by_cases hn : n < A
   · have hnr : n % B < B := mod_lt n dG
     have hnq : n / B < p := div_lt_of_lt_mul (by rwa [← bN])
     have bU : n = n % B + B * (n / B) := (mod_add_div n B).symm
     have dL : (∑ s ∈ range p, ∑ x ∈ range B,
         if n = x + B * s then fib ((x + B * (p - 1) : ℕ) : ℤ) else 0) =
         fib ((n % B + B * (p - 1) : ℕ) : ℤ) := by
       rw [sum_eq_single (n / B), sum_eq_single (n % B)]
       · simp [← bU]
       · intro x _ hne; exact if_neg fun h => hne (by linarith)
       · exact fun h => absurd (mem_range.mpr hnr) h
       · intro s _ hne; refine sum_eq_zero fun x hx => if_neg fun h => hne ?_
         have := mem_range.mp hx
         rw [h, Nat.add_mul_div_left _ _ dG, Nat.div_eq_of_lt this, zero_add]
       · exact fun h => absurd (mem_range.mpr hnq) h
     rw [dL, sum_ite_eq (range A), if_pos (mem_range.mpr hn), sum_ite_eq (range (B * (p - 1)))]
     by_cases hlt : n < B * (p - 1)
     · rw [if_pos (mem_range.mpr hlt)]; ring1
     · rw [if_neg (by simpa using hlt)]
       have hqp : n / B = p - 1 := by
         by_contra hne; have := Nat.mul_le_mul_left B (show n / B + 1 ≤ p - 1 by omega)
         rw [Nat.mul_add, mul_one] at this; omega
       rw [sub_zero]; congr 2; rw [← hqp]; exact bU
   · have hn2 : ¬ n < B * (p - 1) := fun h => hn (lt_of_lt_of_le h (by rw [bN]; gcongr; omega))
     rw [sum_ite_eq, if_neg (by simpa using hn), sum_ite_eq, if_neg (by simpa using hn2), sub_zero]
     refine (sum_eq_zero fun s hs => sum_eq_zero fun x hx => if_neg fun h => hn ?_).symm
     have := mem_range.mp hx; have := Nat.mul_le_mul_left B (show s + 1 ≤ p from mem_range.mp hs)
     rw [h, bN, Nat.mul_add, mul_one] at *; omega
 have nY : cyclotomic A ℂ ∣ R := by
   have := dvd_sub nZ ⟨_, aB.trans (mul_comm _ _)⟩
   rwa [sub_sub_cancel] at this
 have hR0 : R = 0 := by
   by_contra hne
   have hdeg := Polynomial.natDegree_le_of_dvd nY hne; rw [Polynomial.natDegree_cyclotomic,
     show A.totient = B * (p - 1) by
       simpa [A, B, mul_comm] using Nat.totient_prime_pow hp (by omega : 0 < a)] at hdeg
   have aE : 0 < B * (p - 1) := Nat.mul_pos dG (by have := hp.two_le; omega)
   have hlt : R.natDegree < B * (p - 1) :=
     lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ((Finset.sup_lt_iff aE).mpr fun j hj =>
       lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (mem_range.mp hj))
   omega
 have BB : ∀ r < B, ∀ s < p, fib ((r + B * s : ℕ) : ℤ) = fib ((r + B * (p - 1) : ℕ) : ℤ) :=
   fun r hr s hs => by
     by_cases hsp : s = p - 1
     · rw [hsp]
     · have hlt : r + B * s < B * (p - 1) := by
         have : B * (s + 1) ≤ B * (p - 1) := Nat.mul_le_mul_left B (by omega); linarith
       have hc := congr_arg (fun Q => Polynomial.coeff Q (r + B * s)) hR0
       simp only [R, Polynomial.coeff_zero, finsetSum_coeff, coeff_C_mul,
         coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq,
         if_pos (mem_range.mpr hlt),
         add_mul_mod_self_left, mod_eq_of_lt hr] at hc
       exact sub_eq_zero.mp hc
 intro r₀ t
 have hBz : (0 : ℤ) < B := Nat.cast_pos.mpr dG; have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
 set r₁ := (r₀ % (B : ℤ)).toNat
 have hr₁c : (r₁ : ℤ) = r₀ % B := toNat_of_nonneg (emod_nonneg _ hBz.ne')
 have hr₁lt : r₁ < B := by have := emod_lt_of_pos r₀ hBz; omega
 have gJ : ∀ z : ℤ, z % B = r₁ → fib z = fib ((r₁ + B * (p - 1) : ℕ) : ℤ) := fun z hz => by
   set s := ((z / (B : ℤ)) % (p : ℤ)).toNat
   have hsc : (s : ℤ) = (z / B) % p := toNat_of_nonneg (emod_nonneg _ hpz.ne')
   have hslt : s < p := by have := emod_lt_of_pos (z / (B : ℤ)) hpz; omega
   refine (eU z ((r₁ + B * s : ℕ) : ℤ) ?_).trans (BB r₁ hr₁lt s hslt)
   refine ⟨(z / B) / p, ?_⟩
   have h1 := emod_add_mul_ediv z (B : ℤ); have h2 := emod_add_mul_ediv (z / (B : ℤ)) (p : ℤ)
   rw [hz, ← h2, ← hsc] at h1; push_cast [bN]; linear_combination -h1
 exact (gJ _ (by change (r₀ + t * (B : ℤ)) % (B : ℤ) = r₁; rw [add_mul_emod_self_right,
                  hr₁c])).trans
   (gJ r₀ hr₁c.symm).symm
private lemma e5 {A M : ℕ} (hA : 0 < A) (hM : 0 < M) (hcop : Coprime A M) :
   ∃ u v : ℤ, u * (M : ℤ) + v * (A : ℤ) = 1 ∧
     ∀ e : ℤ, root (A * M) e = root A (u * e) * root M (v * e) := by
 have hgcd : ((Nat.gcd A M : ℕ) : ℤ) = (A : ℤ) * Nat.gcdA A M + (M : ℤ) * Nat.gcdB A M :=
   Nat.gcd_eq_gcd_ab A M
 rw [hcop.gcd_eq_one, cast_one] at hgcd
 refine ⟨Nat.gcdB A M, Nat.gcdA A M, by linarith, fun e => ?_⟩
 have h1 : root A (Nat.gcdB A M * e) = root (A * M) (Nat.gcdB A M * e * (M : ℤ)) :=
   (r_mr hM.ne' A _).symm
 have h2 : root M (Nat.gcdA A M * e) = root (A * M) ((A : ℤ) * (Nat.gcdA A M * e)) :=
   (rml hA.ne' M _).symm
 rw [h1, h2, ← r_ad]; congr 1; linear_combination e * hgcd
private lemma nsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = cJ z * z := by
 rw [mul_comm, mul_conj, Complex.normSq_eq_norm_sq]; push_cast
 rfl
private lemma u_ci {z : ℂ} (hz : ‖z‖ = 1) : cJ z = z⁻¹ := by
 have hne : z ≠ 0 := by intro h; simp [h] at hz
 have h := nsq z; rw [hz, Complex.ofReal_one, one_pow] at h; exact eq_inv_of_mul_eq_one_left h.symm
private lemma u2_u {u₁ u₂ w : ℂ}
   (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (hw : ‖w‖ = 1) (h : u₁ + u₂ = w) :
   (u₁ = w * root 6 1 ∧ u₂ = w * root 6 (-1)) ∨
   (u₁ = w * root 6 (-1) ∧ u₂ = w * root 6 1) := by
 have cY : w ≠ 0 := by intro h0; simp [h0] at hw
 set a : ℂ := u₁ / w; set b : ℂ := u₂ / w; have ha : ‖a‖ = 1 := by simp [a, h₁, hw]
 have hb : ‖b‖ = 1 := by simp [b, h₂, hw]
 have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, h, div_self cY]
 have hane : a ≠ 0 := by intro h0; simp [h0] at ha
 have hbne : b ≠ 0 := by intro h0; simp [h0] at hb
 have jI : a⁻¹ + b⁻¹ = 1 := by
   rw [← u_ci ha, ← u_ci hb, ← map_add, hab, map_one]
 have eI : a * b = 1 := by
   have : (a + b) / (a * b) = 1 := by
     rw [add_div, div_mul_cancel_left₀ hane, div_mul_cancel_right₀ hbne, add_comm]; exact jI
   rw [hab, div_eq_one_iff_eq (mul_ne_zero hane hbne)] at this; exact this.symm
 have kP : a ^ 2 - a + 1 = 0 := by
   have mG : b = 1 - a := by linear_combination hab
   rw [mG] at eI; linear_combination -eI
 set ζ : ℂ := root 6 1; have hζ3 : ζ ^ 3 = -1 := by
   dsimp [ζ]; rw [r_pw, one_mul]; exact k5 (by norm_num : 0 < 3)
 have hζ_ne : ζ ≠ -1 := by
   intro heq
   have h13 : root 6 1 = root 6 3 := by
     have hh : root 6 3 = -1 := k5 (by norm_num : 0 < 3); rw [← hh] at heq; exact heq
   rw [rt_e (by norm_num)] at h13; omega
 have hζ_quad : ζ ^ 2 - ζ + 1 = 0 := by
   have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by
     calc (ζ + 1) * (ζ ^ 2 - ζ + 1) = ζ ^ 3 + 1 := by ring1
       _ = 0 := by rw [hζ3]; ring1
   exact (mul_eq_zero.mp this).resolve_left (by intro h0; exact hζ_ne (by linear_combination h0))
 have hζ_inv : root 6 (-1) = 1 - ζ := by
   rw [r_ng]; have aP : ζ * (1 - ζ) = 1 := by linear_combination -hζ_quad
   exact inv_eq_of_mul_eq_one_right aP
 have bB : (a - ζ) * (a - (1 - ζ)) = 0 := by
   linear_combination kP - hζ_quad
 rcases mul_eq_zero.mp bB with h1|h2
 · left
   have ha' : a = ζ := sub_eq_zero.mp h1
   have hb' : b = root 6 (-1) := by rw [hζ_inv, ← ha']; linear_combination hab
   exact ⟨by rw [← ha']; dsimp [a]; exact (mul_div_cancel₀ u₁ cY).symm,
          by rw [← hb']; dsimp [b]; exact (mul_div_cancel₀ u₂ cY).symm⟩
 · right
   have ha' : a = root 6 (-1) := by rw [hζ_inv]; exact sub_eq_zero.mp h2
   have hb' : b = ζ := by
     have : a = 1 - ζ := sub_eq_zero.mp h2; linear_combination hab - this
   exact ⟨by rw [← ha']; dsimp [a]; exact (mul_div_cancel₀ u₁ cY).symm,
          by rw [← hb']; dsimp [b]; exact (mul_div_cancel₀ u₂ cY).symm⟩
private lemma j7 {M : ℕ} (hM : 0 < M) (h3 : ¬ 3 ∣ M)
   (a b c : ℤ) : root M a + root M b ≠ root M c := by
 intro heq
 have h := u2_u (r_nm M a) (r_nm M b) (r_nm M c) heq
 have hζ : root M (a - c) = root 6 1 ∨ root M (a - c) = root 6 (-1) := by
   rcases h with ⟨h1, _⟩|⟨h1, _⟩
   · left; rw [r_sb, h1, mul_div_cancel_left₀ _ (r_n0 M c)]
   · right; rw [r_sb, h1, mul_div_cancel_left₀ _ (r_n0 M c)]
 have aF : (root 6 1) ^ (2 * M) = 1 := by
   rcases hζ with h1|h1
   · rw [← h1, mul_comm 2 M, pow_mul, r_ps hM.ne', one_pow]
   · have aI : root 6 1 = (root M (a - c))⁻¹ := by
       rw [h1, r_ng, inv_inv]
     rw [aI, inv_pow, mul_comm 2 M, pow_mul, r_ps hM.ne', one_pow, inv_one]
 rw [r_pw, one_mul, rt1 (by norm_num)] at aF; have : 6 ∣ 2 * M := by exact_mod_cast aF
 exact h3 (by omega)
private lemma u3_0 {u₁ u₂ u₃ : ℂ}
   (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h : u₁ + u₂ + u₃ = 0) :
   (u₂ = u₁ * root 3 1 ∧ u₃ = u₁ * root 3 2) ∨
   (u₂ = u₁ * root 3 2 ∧ u₃ = u₁ * root 3 1) := by
 have heq : u₂ + u₃ = -u₁ := by linear_combination h
 have hnm : ‖-u₁‖ = 1 := by rw [norm_neg, h₁]
 have hr1 : -root 6 1 = root 3 2 := by
   rw [← r_ah (by norm_num : 0 < 3) 1]; simpa using rml (by norm_num : (2 : ℕ) ≠ 0) 3 2
 have hr2 : -root 6 (-1) = root 3 1 := by
   rw [← r_ah (by norm_num : 0 < 3) (-1)]; simpa using rml (by norm_num : (2 : ℕ) ≠ 0) 3 1
 rcases u2_u h₂ h₃ hnm heq with ⟨ha, hb⟩|⟨ha, hb⟩
 · right
   exact ⟨by rw [ha, neg_mul, ← mul_neg, hr1], by rw [hb, neg_mul, ← mul_neg, hr2]⟩
 · left
   exact ⟨by rw [ha, neg_mul, ← mul_neg, hr2], by rw [hb, neg_mul, ← mul_neg, hr1]⟩
private lemma zc {u₁ u₂ u₃ u₄ : ℂ}
   (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h₄ : ‖u₄‖ = 1)
   (h : u₁ + u₂ + u₃ + u₄ = 0) :
   u₁ + u₂ = 0 ∨ u₁ + u₃ = 0 ∨ u₁ + u₄ = 0 := by
 have h1ne : u₁ ≠ 0 := by intro h0; simp [h0] at h₁
 have h2ne : u₂ ≠ 0 := by intro h0; simp [h0] at h₂
 have h3ne : u₃ ≠ 0 := by intro h0; simp [h0] at h₃
 have h4ne : u₄ ≠ 0 := by intro h0; simp [h0] at h₄
 have jI : u₁⁻¹ + u₂⁻¹ + u₃⁻¹ + u₄⁻¹ = 0 := by
   rw [← u_ci h₁, ← u_ci h₂, ← u_ci h₃, ← u_ci h₄, ← map_add, ← map_add, ← map_add, h, map_zero]
 have bB : (u₁ + u₂) * (u₁ + u₃) * (u₁ + u₄) = 0 := by
   have aI : u₂ * u₃ * u₄ + u₁ * u₃ * u₄ + u₁ * u₂ * u₄ + u₁ * u₂ * u₃ = 0 := by
     have h0 := congr_arg (fun z => z * (u₁ * u₂ * u₃ * u₄)) jI
     simp only [zero_mul, add_mul] at h0
     have t1 : u₁⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₂ * u₃ * u₄ := by field_simp
     have t2 : u₂⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₃ * u₄ := by field_simp
     have t3 : u₃⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₂ * u₄ := by field_simp
     have t4 : u₄⁻¹ * (u₁ * u₂ * u₃ * u₄) = u₁ * u₂ * u₃ := by field_simp
     rw [t1, t2, t3, t4] at h0; exact h0
   have hu4 : u₄ = -(u₁ + u₂ + u₃) := by linear_combination h
   rw [hu4] at aI ⊢; linear_combination aI
 rcases mul_eq_zero.mp bB with h123|h14
 · rcases mul_eq_zero.mp h123 with h12|h13
   · exact Or.inl h12
   · exact Or.inr (Or.inl h13)
 · exact Or.inr (Or.inr h14)
private def PFr {ι : Type*} (u : ι → ℂ) (R : Finset ι) : Prop :=
 ∀ p ∈ R, ∀ q ∈ R, u p + u q ≠ 0
private lemma h8 {ι : Type*} {u : ι → ℂ} {R : Finset ι}
   (BA : ∀ p ∈ R, ‖u p‖ = 1) (hpf : PFr u R) (hsum : ∑ p ∈ R, u p = 0) :
   R.card ≠ 1 ∧ R.card ≠ 2 ∧ R.card ≠ 4 := by
 classical
 refine ⟨?_, ?_, ?_⟩
 · intro h1
   obtain ⟨a, rfl⟩ := card_eq_one.mp h1; simp only [sum_singleton] at hsum
   have := BA a (Finset.mem_singleton_self a); simp [hsum] at this
 · intro h2
   obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2; rw [sum_pair hab] at hsum
   exact hpf a (by simp) b (by simp) hsum
 · intro h4
   obtain ⟨a, S3, ha, rfl, h3⟩ := Finset.card_eq_succ.mp h4
   obtain ⟨b, S2, hb, rfl, h2⟩ := Finset.card_eq_succ.mp h3
   obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp h2
   simp only [sum_insert ha, sum_insert hb, sum_pair hcd] at hsum
   have h4' : u a + u b + u c + u d = 0 := by linear_combination hsum
   rcases zc (BA a (by simp)) (BA b (by simp))
     (BA c (by simp)) (BA d (by simp)) h4' with hab|hac|had
   · exact hpf a (by simp) b (by simp) hab
   · exact hpf a (by simp) c (by simp) hac
   · exact hpf a (by simp) d (by simp) had
private lemma hX {ι : Type*} {u : ι → ℂ} {R : Finset ι}
   (BA : ∀ p ∈ R, ‖u p‖ = 1) (h3 : R.card = 3) (hsum : ∑ p ∈ R, u p = 0) :
   ∃ (w : ℂ) (f : Fin 3 → ι), ‖w‖ = 1 ∧ Injective f ∧
     (∀ k, f k ∈ R) ∧ (∀ k : Fin 3, u (f k) = w * root 3 (k : ℕ)) := by
 classical
 obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
 have hs : u a + u b + u c = 0 := by
   simp only [sum_insert (by simp [hab, hac] : a ∉ ({b, c} : Finset ι)), sum_pair hbc] at hsum
   linear_combination hsum
 rcases u3_0 (BA a (by simp)) (BA b (by simp))
   (BA c (by simp)) hs with ⟨hb, hc⟩|⟨hb, hc⟩
 · refine ⟨u a, ![a, b, c], BA a (by simp), ?_, ?_, ?_⟩
   · intro i j hij
     fin_cases i <;> fin_cases j <;> simp_all
   · intro k; fin_cases k <;> simp
   · intro k; fin_cases k <;> simp [r_0, hb, hc]
 · refine ⟨u a, ![a, c, b], BA a (by simp), ?_, ?_, ?_⟩
   · intro i j hij
     fin_cases i <;> fin_cases j <;> simp_all
   · intro k; fin_cases k <;> simp
   · intro k; fin_cases k <;> simp [r_0, hb, hc]
private lemma hU {ι : Type*} [DecidableEq ι] {u : ι → ℂ} (S : Finset ι)
   (hne : ∀ p ∈ S, u p ≠ 0) :
   ∃ (R : Finset ι) (τ : ι → ι), R ⊆ S ∧ PFr u R ∧ (∑ p ∈ R, u p) = (∑ p ∈ S, u p) ∧
     (S \ R).card % 2 = 0 ∧
     (∀ p ∈ S \ R, τ p ∈ S \ R ∧ τ p ≠ p ∧ τ (τ p) = p ∧ u (τ p) + u p = 0) := by
 induction hn : S.card using Nat.strong_induction_on generalizing S with
 | h k ih =>
   by_cases hpf : PFr u S
   · refine ⟨S, id, Finset.Subset.rfl, hpf, rfl, by simp, by simp⟩
   · unfold PFr at hpf
     have hex : ∃ p ∈ S, ∃ q ∈ S, u p + u q = 0 := by
       by_contra hno
       apply hpf
       intro p hp q hq hpq
       exact hno ⟨p, hp, q, hq, hpq⟩
     obtain ⟨p, hp, q, hq, hpq⟩ := hex; have cH : p ≠ q := by
       intro heq; subst heq
       exact hne p hp (by linear_combination hpq / 2)
     let S' : Finset ι := (S.erase p).erase q
     have hS'sub : S' ⊆ S := (erase_subset q _).trans (erase_subset p S)
     have hq' : q ∈ S.erase p := mem_erase.mpr ⟨Ne.symm cH, hq⟩; have hcard' : S'.card < k := by
       have h1 : S'.card = (S.erase p).card - 1 := card_erase_of_mem hq'
       have h2 : (S.erase p).card = S.card - 1 := card_erase_of_mem hp
       have h3 : 2 ≤ S.card := one_lt_card.mpr ⟨p, hp, q, hq, cH⟩; omega
     obtain ⟨R, τ, hRS', hpfR, hsumR, heven, hτ⟩ :=
       ih S'.card hcard' S' (fun x hx => hne x (hS'sub hx)) rfl
     have hpR : p ∉ R := fun h => (mem_erase.mp (erase_subset q _ (hRS' h))).1 rfl
     have hqR : q ∉ R := fun h => (mem_erase.mp (hRS' h)).1 rfl
     let τ' : ι → ι := fun x => if x = p then q else if x = q then p else τ x
     have hS_eq : S = insert p (insert q S') := by
       ext x
       simp only [S', mem_insert, mem_erase]
       by_cases hxp : x = p
       · subst hxp; simp [hp]
       · by_cases hxq : x = q
         · subst hxq; simp [hq]
         · simp [hxp, hxq]
     have nG : p ∉ insert q S' := by simp [S', cH]
     have nC : q ∉ S' := Finset.notMem_erase q _
     have dE : S \ R = insert p (insert q (S' \ R)) := by
       ext x
       simp only [mem_sdiff, mem_insert, S', mem_erase]
       by_cases hxp : x = p
       · subst hxp; simp [hp, hpR]
       · by_cases hxq : x = q
         · subst hxq; simp [hq, hqR]
         · simp [hxp, hxq]
     refine ⟨R, τ', hRS'.trans hS'sub, hpfR, ?_, ?_, ?_⟩
     · rw [hsumR, hS_eq, sum_insert nG, sum_insert nC]
       linear_combination -hpq
     · rw [dE, card_insert_of_notMem (by simp [S', cH]), card_insert_of_notMem (by simp [S'])]
       omega
     · intro x hx
       rw [dE] at hx ⊢; rcases mem_insert.mp hx with rfl|hx1
       · refine ⟨by simp [τ'], by simp [τ', Ne.symm cH], by simp [τ', Ne.symm cH], ?_⟩
         simp only [τ', if_true]; linear_combination hpq
       · rcases mem_insert.mp hx1 with rfl|hx2
         · refine ⟨by simp [τ', Ne.symm cH], by simp [τ', cH, Ne.symm cH],
             by simp [τ', Ne.symm cH], ?_⟩
           simp only [τ', if_neg (Ne.symm cH), if_true]; exact hpq
         · have hxp : x ≠ p := by intro h; subst h; simp [S'] at hx2
           have hxq : x ≠ q := by intro h; subst h; simp [S'] at hx2
           obtain ⟨ht1, ht2, ht3, ht4⟩ := hτ x hx2
           have htp : τ x ≠ p := by intro h; rw [h] at ht1; simp [S'] at ht1
           have htq : τ x ≠ q := by intro h; rw [h] at ht1; simp [S'] at ht1
           simp only [τ', if_neg hxp, if_neg hxq, if_neg htp, if_neg htq, mem_insert]
           exact ⟨Or.inr (Or.inr ht1), ht2, ht3, ht4⟩
private lemma j4 {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (c8 : p ∣ N) :
   ∃ a M : ℕ, 1 ≤ a ∧ 0 < M ∧ Coprime p M ∧ N = p ^ a * M := by
 let a : ℕ := N.factorization p
 have nX : p ^ a ∣ N := Nat.ordProj_dvd N p
 let M : ℕ := N / p ^ a
 have fL : N = p ^ a * M := (Nat.mul_div_cancel' nX).symm; have jR : 0 < M := by
   rcases Nat.eq_zero_or_pos M with h0|aE
   · rw [h0, mul_zero] at fL; omega
   · exact aE
 have eA : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hN.ne'; have ha1 : 1 ≤ a := by
   rcases Nat.eq_zero_or_pos a with h0|aE
   · simp only [h0, pow_zero, one_mul] at fL
     rw [← fL] at eA; exact absurd c8 eA
   · exact aE
 exact ⟨a, M, ha1, jR, hp.coprime_iff_not_dvd.mpr eA, fL⟩
private lemma j3 {ι : Type*} (u : ι → ℂ) (R : Finset ι)
   {p a M : ℕ} (hp : p.Prime) (hM : 0 < M) (hcop : Coprime p M)
   (aF : ∀ i ∈ R, (u i) ^ (p ^ a * M) = 1) :
   ∃ r b : ι → ℤ, (∀ i ∈ R, u i = root (p ^ a) (r i) * root M (b i)) ∧
     (∀ i ∈ R, u i = 1 → (p ^ a : ℤ) ∣ r i ∧ (M : ℤ) ∣ b i) := by
 classical
 have BC : 0 < p ^ a := pow_pos hp.pos a; have jQ : 0 < p ^ a * M := Nat.mul_pos BC hM
 obtain ⟨u₀, v₀, _, bU⟩ := e5 BC hM (hcop.pow_left a)
 let e : ι → ℤ := fun i => if hi : i ∈ R then ↑(Classical.choose (f8 jQ (aF i hi))) else 0
 have he : ∀ i ∈ R, u i = root (p ^ a * M) (e i) := by
   intro i hi
   dsimp only [e]; rw [dif_pos hi]; exact (Classical.choose_spec (f8 jQ (aF i hi))).2
 refine ⟨fun i => u₀ * e i, fun i => v₀ * e i, ?_, ?_⟩
 · intro i hi; rw [he i hi, bU]
 · intro i hi h1
   rw [he i hi, rt1 jQ] at h1; rcases h1 with ⟨q, hq⟩
   exact ⟨⟨u₀ * (M : ℤ) * q, by push_cast at hq ⊢; linear_combination u₀ * hq⟩,
          ⟨v₀ * (p ^ a : ℤ) * q, by push_cast at hq ⊢; linear_combination v₀ * hq⟩⟩
private lemma cs0 {ι : Type*} (S : Finset ι) {p a M : ℕ}
   (hp : p.Prime) (ha : 1 ≤ a) (hM : 0 < M) (hcop : Coprime p M)
   (r b : ι → ℤ)
   (hsum : ∑ i ∈ S, root (p ^ a) (r i) * root M (b i) = 0) (r₀ : ℤ) :
   (∑ i ∈ S with (p ^ (a - 1) : ℤ) ∣ r i - r₀, root (p ^ a) (r i) * root M (b i)) = 0 := by
 have bI := j5 S hp ha hM hcop r b hsum; set B : ℕ := p ^ (a - 1); set A : ℕ := p ^ a
 have bN : A = B * p := by dsimp [A, B]; rw [← pow_succ]; congr 1; omega
 have dG : 0 < B := pow_pos hp.pos _; have BC : 0 < A := pow_pos hp.pos _
 have hpart : (∑ t ∈ range p, ∑ i ∈ S with (A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ)),
       root A (r i) * root M (b i)) =
     ∑ i ∈ S with (B : ℤ) ∣ r i - r₀, root A (r i) * root M (b i) := by
   simp only [sum_filter]; rw [sum_comm]
   refine sum_congr rfl fun i _ => ?_
   by_cases hd : (B : ℤ) ∣ r i - r₀
   · rw [if_pos hd]
     rcases hd with ⟨q, hq⟩
     set t0 : ℕ := (q % (p : ℤ)).toNat; have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
     have hnn : 0 ≤ q % (p : ℤ) := emod_nonneg q hpz.ne'
     have hlt : q % (p : ℤ) < (p : ℤ) := emod_lt_of_pos q hpz
     have ht0 : (t0 : ℤ) = q % (p : ℤ) := toNat_of_nonneg hnn
     have dN : t0 ∈ range p := mem_range.mpr (by omega); rw [sum_eq_single t0]
     · have hdA : (A : ℤ) ∣ r i - (r₀ + (t0 : ℤ) * (B : ℤ)) := by
         refine ⟨q / (p : ℤ), ?_⟩
         have hA' : (A : ℤ) = (B : ℤ) * (p : ℤ) := by exact_mod_cast bN
         rw [hA', ht0]; have := emod_add_mul_ediv q (p : ℤ); linear_combination hq - (B : ℤ) * this
       rw [if_pos hdA]
     · intro t ht hne
       rw [mem_range] at ht; have nK : ¬ ((A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ))) := by
         intro hdA
         rcases hdA with ⟨w, hw⟩
         have hA' : (A : ℤ) = (B : ℤ) * (p : ℤ) := by exact_mod_cast bN
         rw [hA'] at hw; have hqp : q - (t : ℤ) = (p : ℤ) * w := by
           have hBne : (B : ℤ) ≠ 0 := by positivity
           apply mul_left_cancel₀ hBne
           have hq' : (B : ℤ) * (q - (t : ℤ)) = (B : ℤ) * ((p : ℤ) * w) := by
             have aB : r i - (r₀ + (t : ℤ) * (B : ℤ)) = (r i - r₀) - (B : ℤ) * (t : ℤ) := by ring1
             rw [aB, hq] at hw; linarith
           exact hq'
         have dZ : q % (p : ℤ) = (t : ℤ) := by
           have h1 : q = (t : ℤ) + w * (p : ℤ) := by linarith
           rw [h1, add_mul_emod_self_right, emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
         exact hne (by omega)
       rw [if_neg nK]
     · intro h; exact absurd dN h
   · rw [if_neg hd]
     refine sum_eq_zero fun t _ => ?_
     have nK : ¬ ((A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ))) := by
       intro hdA
       apply hd
       rcases hdA with ⟨w, hw⟩
       have hA' : (A : ℤ) = (B : ℤ) * (p : ℤ) := by exact_mod_cast bN
       rw [hA'] at hw
       refine ⟨(t : ℤ) + (p : ℤ) * w, ?_⟩
       linear_combination hw
     rw [if_neg nK]
 change (∑ i ∈ S with (B : ℤ) ∣ r i - r₀, root A (r i) * root M (b i)) = 0
 rw [← hpart]; have aK : ∀ t ∈ range p, (∑ i ∈ S with (A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ)),
       root A (r i) * root M (b i)) =
     (root A r₀ * ∑ i ∈ S with (A : ℤ) ∣ r i - r₀, root M (b i)) * root p (t : ℤ) := by
   intro t _
   have kK : ∀ i ∈ S.filter (fun i => (A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ))),
       root A (r i) * root M (b i) = root A r₀ * root p (t : ℤ) * root M (b i) := by
     intro i hi
     have hri : root A (r i) = root A (r₀ + (t : ℤ) * (B : ℤ)) :=
       (rt_e BC _ _).mpr (mem_filter.mp hi).2
     rw [hri, r_ad]; have hBp : root A ((t : ℤ) * (B : ℤ)) = root p (t : ℤ) := by
       rw [bN, mul_comm (t : ℤ) (B : ℤ)]; exact rml dG.ne' p (t : ℤ)
     rw [hBp]
   have hsl' : (∑ i ∈ S with (A : ℤ) ∣ r i - (r₀ + (t : ℤ) * (B : ℤ)), root M (b i)) =
       (∑ i ∈ S with (A : ℤ) ∣ r i - r₀, root M (b i)) := bI r₀ (t : ℤ)
   rw [sum_congr rfl kK, ← mul_sum, hsl']; ring1
 rw [sum_congr rfl aK, ← mul_sum, gsr hp, mul_zero]
private lemma hE {ι : Type*} (u : ι → ℂ) (R : Finset ι)
   (hsum : ∑ i ∈ R, u i = 0) (kH : ∀ T ⊆ R, T.Nonempty → (∑ i ∈ T, u i) = 0 → T = R)
   (hone : ∃ i0 ∈ R, u i0 = 1) {N : ℕ} (hN : 0 < N) (aF : ∀ i ∈ R, (u i) ^ N = 1) :
   ∃ N0 : ℕ, 0 < N0 ∧ Squarefree N0 ∧ (∀ p : ℕ, p.Prime → p ∣ N0 → p ≤ R.card) ∧
     ∀ i ∈ R, (u i) ^ N0 = 1 := by
 classical
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases gJ : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ∀ i ∈ R, (u i) ^ (N / p) = 1
   · obtain ⟨p, hp, hpN, aF'⟩ := gJ
     exact ih (N / p) (Nat.div_lt_self hN hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos)
       aF'
   obtain ⟨i0, hi0, hui0⟩ := hone
   have hlow : ∀ {p a M : ℕ}, p.Prime → 1 ≤ a → 0 < M → Coprime p M → N = p ^ a * M →
       ∀ {r b : ι → ℤ}, (∀ i ∈ R, u i = root (p ^ a) (r i) * root M (b i)) →
       (∀ i ∈ R, (p : ℤ) ∣ r i) → False := fun {p a M} hp ha hM _ hNe {r b} hrb hd =>
     gJ ⟨p, hp, hNe ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) M, fun i hi => by
       rcases hd i hi with ⟨w, hw⟩
       have hNp : N / p = p ^ (a - 1) * M := by
         rw [hNe, show p ^ a * M = p * (p ^ (a - 1) * M) by
           rw [← mul_assoc, ← pow_succ']; congr 2; omega, Nat.mul_div_cancel_left _ hp.pos]
       rw [hrb i hi, hNp, mul_pow, r_pw, r_pw, (rt1 (pow_pos hp.pos a) _).mpr ⟨w * M, by
           push_cast [hw]; rw [show (p : ℤ) ^ a = p * (p : ℤ) ^ (a - 1) by
             rw [← pow_succ']; congr 1; omega]; ring1⟩,
         (rt1 hM _).mpr ⟨b i * (p ^ (a - 1) : ℕ), by push_cast; ring1⟩, one_mul]⟩
   have hsq : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => by
     obtain ⟨a, M, ha1, hM, hcop, hNe⟩ := j4 hN hp (dvd_trans ⟨p, rfl⟩ hpp)
     have ha2 : 2 ≤ a := by_contra fun h => by
       rw [show a = 1 by omega, pow_one] at hNe; rcases hpp with ⟨q, hq⟩
       exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ⟨q,
         eq_of_mul_eq_mul_left hp.pos (by linarith)⟩)
     obtain ⟨r, b, hrb, hr1⟩ := j3 u R hp hM hcop (fun i hi => hNe ▸ aF i hi)
     let T := R.filter (fun i => (p ^ (a - 1) : ℤ) ∣ r i - 0)
     have hiT : i0 ∈ T := mem_filter.mpr ⟨hi0, by
       simpa using dvd_trans (pow_dvd_pow (p : ℤ) (sub_le a 1)) (hr1 i0 hi0 hui0).1⟩
     have hTR := kH T (filter_subset _ R) ⟨i0, hiT⟩
       ((sum_congr rfl fun i hi => hrb i (mem_filter.mp hi).1).trans
         (cs0 R hp ha1 hM hcop r b
           ((sum_congr rfl fun i hi => (hrb i hi).symm).trans hsum) 0))
     exact hlow hp ha1 hM hcop hNe hrb fun i hi =>
       dvd_trans (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) (show 1 ≤ a - 1 by omega))
         (by rw [← hTR] at hi; simpa only [cast_pow, sub_zero] using (mem_filter.mp hi).2)
   refine ⟨N, hN, hsq, fun p hp hpN => ?_, aF⟩
   obtain ⟨a, M, ha1, hM, hcop, hNe⟩ := j4 hN hp hpN
   obtain rfl : a = 1 := by_contra fun h => Nat.squarefree_iff_prime_squarefree.mp hsq p hp
     (hNe ▸ dvd_mul_of_dvd_left (by simpa [sq] using pow_dvd_pow p (show 2 ≤ a by omega)) M)
   obtain ⟨r, b, hrb, hr1⟩ := j3 u R hp hM hcop (a := 1)
     (fun i hi => hNe ▸ aF i hi)
   have hsl := j5 R hp le_rfl hM hcop r b
     ((sum_congr rfl fun i hi => (hrb i hi).symm).trans hsum)
   have hf0 : (∑ i ∈ R with (p : ℤ) ∣ r i - 0, root M (b i)) ≠ 0 := fun h0 => by
     let F := R.filter (fun i => (p : ℤ) ∣ r i - 0)
     have hiF : i0 ∈ F := mem_filter.mpr ⟨hi0, by simpa using (hr1 i0 hi0 hui0).1⟩
     have hFu : (∑ i ∈ F, u i) = 0 := by
       rw [sum_congr rfl fun i hi => show u i = root M (b i) by
         rw [hrb i (mem_filter.mp hi).1, pow_one,
           (rt1 hp.pos _).mpr (by simpa using (mem_filter.mp hi).2), one_mul], h0]
     have hFR := kH F (filter_subset _ R) ⟨i0, hiF⟩ hFu
     exact hlow hp le_rfl hM hcop hNe hrb fun i hi =>
       by rw [← hFR] at hi; simpa only [pow_one, sub_zero] using (mem_filter.mp hi).2
   have aG : ∀ t ∈ range p, 1 ≤ (R.filter (fun i => (p : ℤ) ∣ r i - t)).card :=
     fun t _ => card_pos.mpr (nonempty_of_ne_empty fun he =>
       hf0 (by have h0 := hsl 0 t; simp only [Nat.sub_self, pow_zero, pow_one, mul_one, zero_add,
                he, sum_empty] at h0; exact h0.symm))
   calc p = ∑ _t ∈ range p, 1 := by simp
     _ ≤ ∑ t ∈ range p, _ := sum_le_sum aG
     _ = ((range p).biUnion _).card := (card_biUnion fun t₁ h₁ t₂ h₂ hne =>
         disjoint_left.mpr fun i g₁ g₂ => hne <| by
           simp only [mem_coe, mem_range] at h₁ h₂
           have := Int.eq_zero_of_abs_lt_dvd (dvd_sub (mem_filter.mp g₁).2 (mem_filter.mp g₂).2)
             (abs_lt.mpr ⟨by omega, by omega⟩); omega).symm
     _ ≤ R.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ R)
private lemma n7 {N : ℕ} (hN : 0 < N) (hsq : Squarefree N)
   (hle : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ 5) : N ∣ 30 := by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   rcases eq_or_ne N 1 with rfl|hne1
   · norm_num
   · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hne1
     rcases hpN with ⟨M, rfl⟩
     have jR : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at hN
     have hsqM : Squarefree M := hsq.squarefree_of_dvd (dvd_mul_left M p); have eA : ¬ p ∣ M := by
       intro h
       rcases h with ⟨q, rfl⟩
       exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp ⟨q, by ring1⟩
     have hM30 : M ∣ 30 := ih M (lt_mul_of_one_lt_left jR hp.one_lt) jR hsqM
       (fun q hq hqM => hle q hq (dvd_mul_of_dvd_right hqM p))
     have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
       have h5 := hle p hp (dvd_mul_right p M); have h2 := hp.two_le
       have h4 : p ≠ 4 := fun h => by
         subst h; exact Nat.not_prime_mul (a := 2) (b := 2) (by norm_num) (by norm_num) hp
       omega
     have hp30 : p ∣ 30 := by rcases hp235 with rfl|rfl|rfl <;> norm_num
     exact (hp.coprime_iff_not_dvd.mpr eA).mul_dvd_of_dvd_of_dvd hp30 hM30
private lemma zE {a b n : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : a * b = n) :
   ¬ Nat.Prime n := by
 rw [← h]; exact Nat.not_prime_mul ha hb
private lemma zd {p : ℕ} (hp2 : 2 ≤ p)
   (hnd : ∀ m : ℕ, 2 ≤ m → m < p → ¬ m ∣ p) : Nat.Prime p := by
 rw [Nat.prime_def]
 refine ⟨hp2, fun m hm => ?_⟩
 rcases eq_or_ne m 0 with rfl|hm0
 · rw [zero_dvd_iff] at hm; omega
 · have hle : m ≤ p := Nat.le_of_dvd (by omega) hm
   by_cases h1 : m = 1
   · exact Or.inl h1
   · by_cases hp' : m = p
     · exact Or.inr hp'
     · exact absurd hm (hnd m (by omega) (by omega))
private lemma prime_five : Nat.Prime 5 :=
 zd (by norm_num) (fun m h1 h2 => by interval_cases m <;> omega)
private lemma hS {ι : Type*} (b : ι → ℤ) (S : Finset ι)
   (hpf : PFr (fun i => root 6 (b i)) S)
   (hsum : ∑ i ∈ S, root 6 (b i) = 0) :
   ∃ m : ℕ, S.card = 3 * m ∧ (0 < m → ∃ s0 : ℤ, (s0 = 0 ∨ s0 = 3) ∧ ∀ t ∈ range 3,
         (S.filter (fun i => root 6 (b i) = root 6 (s0 + 4 * (t : ℤ)))).card = m) := by
 classical
 have aZ : ∀ x : ℤ, root 6 x = root 3 (-x) * root 2 x := by
   intro x
   have h1 : root 3 (-x) = root 6 (-2 * x) := by
     have h := (rml (by norm_num : (2 : ℕ) ≠ 0) 3 (-x)).symm
     convert h using 2; ring1
   have h2 : root 2 x = root 6 (3 * x) := by
     simpa using (rml (by norm_num : (3 : ℕ) ≠ 0) 2 x).symm
   rw [h1, h2, ← r_ad]; congr 1; ring1
 have hsum' : ∑ i ∈ S, root (3 ^ 1) (-b i) * root 2 (b i) = 0 := by
   rw [pow_one, ← hsum]; exact sum_congr rfl fun i _ => (aZ (b i)).symm
 have hsl := j5 S prime_three le_rfl (by norm_num : 0 < 2)
   (by norm_num) (fun i => -b i) b hsum'
 let G : ℕ → Finset ι := fun t => S.filter (fun i => (3 : ℤ) ∣ -b i - (-(t : ℤ)))
 have dR : ∀ t < 3, ∀ i ∈ G t, ∀ j ∈ G t, root 2 (b i) = root 2 (b j) := by
   intro t _ i hi j hj
   have hpm : ∀ x : ℤ, root 2 x = 1 ∨ root 2 x = -1 := fun x => by
     rcases Int.even_or_odd x with ⟨q, hq⟩|⟨q, hq⟩
     · left; rw [rt1 (by norm_num)]; exact ⟨q, by omega⟩
     · right; rw [← k5 (by norm_num : 0 < 1), rt_e (by norm_num)]
       exact ⟨q, by omega⟩
   have hri : root 3 (-b i) = root 3 (-(t : ℤ)) :=
     (rt_e (by norm_num) _ _).mpr (mem_filter.mp hi).2
   have hrj : root 3 (-b j) = root 3 (-(t : ℤ)) :=
     (rt_e (by norm_num) _ _).mpr (mem_filter.mp hj).2
   rcases hpm (b i) with h1|h1 <;> rcases hpm (b j) with h2|h2
   · rw [h1, h2]
   · exfalso
     have h0 : root 6 (b i) + root 6 (b j) = 0 := by
       rw [aZ (b i), aZ (b j), hri, hrj, h1, h2]; ring1
     exact hpf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h0
   · exfalso
     have h0 : root 6 (b i) + root 6 (b j) = 0 := by
       rw [aZ (b i), aZ (b j), hri, hrj, h1, h2]; ring1
     exact hpf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h0
   · rw [h1, h2]
 have jS : ∀ t < 3, ‖∑ i ∈ G t, root 2 (b i)‖ = ((G t).card : ℝ) := by
   intro t ht
   rcases (G t).eq_empty_or_nonempty with hemp|⟨a, ha⟩
   · simp [hemp]
   · rw [sum_congr rfl (fun i hi => dR t ht i hi a ha), sum_const,
       nsmul_eq_mul, norm_mul, r_nm, mul_one, Complex.norm_natCast]
 have eJ : ∀ t < 3, (∑ i ∈ G t, root 2 (b i)) = (∑ i ∈ G 0, root 2 (b i)) := by
   intro t _
   simpa [G] using hsl 0 (-(t : ℤ))
 have cP : ∀ t < 3, (G t).card = (G 0).card := by
   intro t ht
   have : ((G t).card : ℝ) = ((G 0).card : ℝ) := by
     rw [← jS t ht, ← jS 0 (by norm_num), eJ t ht]
   exact_mod_cast this
 have cK : Set.PairwiseDisjoint (↑(range 3)) G := by
   intro t₁ ht₁ t₂ ht₂ hne
   simp only [mem_coe, mem_range] at ht₁ ht₂
   refine disjoint_left.mpr fun i h₁ h₂ => ?_
   have d₁ := (mem_filter.mp h₁).2; have d₂ := (mem_filter.mp h₂).2
   have aB : (t₁ : ℤ) - (t₂ : ℤ) = (-b i - -(t₁ : ℤ)) - (-b i - -(t₂ : ℤ)) := by ring1
   have hd : (3 : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) := aB ▸ dvd_sub d₁ d₂
   rcases hd with ⟨q, hq⟩; exact hne (by omega)
 have eO : (range 3).biUnion G = S := by
   ext i; simp only [mem_biUnion, mem_range, G, mem_filter]
   refine ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ?_⟩
   set t : ℕ := (b i % 3).toNat; have hnn : 0 ≤ b i % 3 := emod_nonneg _ (by norm_num)
   have hlt : b i % 3 < 3 := emod_lt_of_pos _ (by norm_num)
   have ht : (t : ℤ) = b i % 3 := toNat_of_nonneg hnn
   refine ⟨t, by omega, hi, ⟨-(b i / 3), ?_⟩⟩
   linarith [emod_add_mul_ediv (b i) 3]
 refine ⟨(G 0).card, ?_, ?_⟩
 · rw [← eO, card_biUnion cK]
   simp only [sum_range_succ, sum_range_zero, zero_add, cP 1 (by norm_num), cP 2 (by norm_num)]
   ring1
 · intro aE
   obtain ⟨a₀, ha₀⟩ := card_pos.mp aE
   let s0 : ℤ := if Even (b a₀) then 0 else 3
   have hs₀_root2 : root 2 (b a₀) = root 6 s0 := by
     dsimp [s0]; split_ifs with hev
     · rcases hev with ⟨q, hq⟩
       rw [r_0, rt1 (by norm_num)]; exact ⟨q, by omega⟩
     · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hev
       rw [show root 6 3 = -1 from k5 (by norm_num : 0 < 3),
         ← k5 (by norm_num : 0 < 1), rt_e (by norm_num)]
       exact ⟨q, by omega⟩
   refine ⟨s0, by dsimp [s0]; split_ifs <;> simp, fun t ht => ?_⟩
   rw [mem_range] at ht; have kQ : 0 < (G t).card := by rw [cP t ht]; exact aE
   obtain ⟨at_, hat⟩ := card_pos.mp kQ; have nW : root 2 (b at_) = root 2 (b a₀) := by
     have heq := eJ t ht; rw [sum_congr rfl (fun i hi => dR t ht i hi at_ hat),
       sum_congr rfl (fun i hi => dR 0 (by norm_num) i hi a₀ ha₀),
       sum_const, sum_const, cP t ht, nsmul_eq_mul, nsmul_eq_mul] at heq
     have hne : ((G 0).card : ℂ) ≠ 0 := cast_ne_zero.mpr aE.ne'; exact mul_left_cancel₀ hne heq
   have gY : S.filter (fun i => root 6 (b i) = root 6 (s0 + 4 * (t : ℤ))) = G t := by
     ext i; simp only [mem_filter, G, and_congr_right_iff]
     intro hiS
     constructor
     · intro h6
       rw [rt_e (by norm_num)] at h6; rcases h6 with ⟨q, hq⟩
       have hs3 : (3 : ℤ) ∣ s0 := by dsimp [s0]; split_ifs <;> norm_num
       rcases hs3 with ⟨w, hw⟩
       exact ⟨-2 * q - w - (t : ℤ), by omega⟩
     · intro h3
       have hiG : i ∈ G t := mem_filter.mpr ⟨hiS, h3⟩
       rw [aZ (b i), (rt_e (by norm_num) _ _).mpr h3, dR t ht i hiG at_ hat, nW, hs₀_root2]
       have hr3 : root 3 (-(t : ℤ)) = root 6 (4 * (t : ℤ)) := by
         have h := (rml (by norm_num : (2 : ℕ) ≠ 0) 3 (-(t : ℤ))).symm
         change root 3 (-(t : ℤ)) = root 6 (2 * -(t : ℤ)) at h; rw [h, rt_e (by norm_num)]
         exact ⟨-(t : ℤ), by ring1⟩
       rw [hr3, ← r_ad, add_comm]
   rw [gY, cP t ht]
private lemma hY {ι : Type*} {u : ι → ℂ} {R : Finset ι}
   {N : ℕ} (hN : 0 < N) (aF : ∀ i ∈ R, (u i) ^ N = 1)
   (hpf : PFr u R) (h5 : R.card = 5) (hsum : ∑ i ∈ R, u i = 0) :
   ∃ (w : ℂ) (f : Fin 5 → ι), (∀ k, f k ∈ R) ∧ Injective f ∧
     (∀ k : Fin 5, u (f k) = w * root 5 (k : ℕ)) := by
 classical
 have BA : ∀ i ∈ R, ‖u i‖ = 1 := by
   intro i hi
   obtain ⟨k, _, hk⟩ := f8 hN (aF i hi); rw [hk, r_nm]
 obtain ⟨i0, hi0⟩ : R.Nonempty := card_pos.mp (by omega); set w₀ : ℂ := u i0
 have hw₀ : ‖w₀‖ = 1 := BA i0 hi0; have hw₀ne : w₀ ≠ 0 := by intro h; simp [h] at hw₀
 let v : ι → ℂ := fun i => u i / w₀
 have fY : ∀ i ∈ R, ‖v i‖ = 1 := fun i hi => by
   simp only [v, norm_div, BA i hi, hw₀, div_one]
 have mP : PFr v R := by
   intro a ha b hb hab
   apply hpf a ha b hb
   have h0 := congr_arg (· * w₀) hab
   simp only [v, add_mul, zero_mul, div_mul_cancel₀ _ hw₀ne] at h0; exact h0
 have fZ : ∑ i ∈ R, v i = 0 := by
   simp only [v, div_eq_mul_inv, ← sum_mul, hsum, zero_mul]
 have hvpow : ∀ i ∈ R, (v i) ^ N = 1 := fun i hi => by
   dsimp only [v, w₀]; rw [div_pow, aF i hi, aF i0 hi0, div_one]
 have hvmin : ∀ T ⊆ R, T.Nonempty → (∑ i ∈ T, v i) = 0 → T = R := by
   intro T hTR hTne hTsum
   have hTpf : PFr v T := fun a ha b hb => mP a (hTR ha) b (hTR hb)
   have hTc := h8 (fun a ha => fY a (hTR ha)) hTpf hTsum
   have hCpf : PFr v (R \ T) := fun a ha b hb => mP a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
   have hCsum : ∑ i ∈ R \ T, v i = 0 := by
     have hs := Finset.sum_sdiff hTR (f := v); rw [hTsum, add_zero, fZ] at hs; exact hs
   have hCc := h8
     (fun a ha => fY a (mem_sdiff.mp ha).1) hCpf hCsum
   have hle : T.card ≤ 5 := h5 ▸ card_le_card hTR; have hcd : (R \ T).card = 5 - T.card := by
     rw [card_sdiff_of_subset hTR, h5]
   have aE : 0 < T.card := card_pos.mpr hTne; exact eq_of_subset_of_card_le hTR (by omega)
 obtain ⟨N0, hN0, hsq, hle, hvpow0⟩ :=
   hE v R fZ hvmin ⟨i0, hi0, div_self hw₀ne⟩ hN hvpow
 have hd30 : N0 ∣ 30 := n7 hN0 hsq (by simpa [h5] using hle)
 have hv30 : ∀ i ∈ R, (v i) ^ (5 ^ 1 * 6) = 1 := by
   intro i hi
   rcases hd30 with ⟨q, hq⟩
   have heq : 5 ^ 1 * 6 = N0 * q := by omega
   rw [heq, pow_mul, hvpow0 i hi, one_pow]
 obtain ⟨r, b, hrb, _⟩ := j3 v R prime_five (by norm_num : 0 < 6) (by norm_num) hv30
 have hsum' : ∑ i ∈ R, root (5 ^ 1) (r i) * root 6 (b i) = 0 := by
   rw [← fZ]; exact sum_congr rfl fun i hi => (hrb i hi).symm
 have hsl := j5 R prime_five le_rfl (by norm_num : 0 < 6)
   (by norm_num) r b hsum'
 let F : ℕ → Finset ι := fun t => R.filter (fun i => (5 : ℤ) ∣ r i - (t : ℤ))
 have bI : ∀ t : ℕ, (∑ i ∈ F t, root 6 (b i)) = (∑ i ∈ F 0, root 6 (b i)) := by
   intro t; simpa [F] using hsl 0 (t : ℤ)
 have cK : Set.PairwiseDisjoint (↑(range 5)) F := by
   intro t₁ ht₁ t₂ ht₂ hne
   simp only [mem_coe, mem_range] at ht₁ ht₂
   refine disjoint_left.mpr fun i h₁ h₂ => ?_
   have d₁ := (mem_filter.mp h₁).2; have d₂ := (mem_filter.mp h₂).2
   have aB : (t₂ : ℤ) - (t₁ : ℤ) = (r i - (t₁ : ℤ)) - (r i - (t₂ : ℤ)) := by ring1
   rcases (aB ▸ dvd_sub d₁ d₂ : (5 : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ)) with ⟨q, hq⟩
   exact hne (by omega)
 have eO : (range 5).biUnion F = R := by
   ext i
   simp only [mem_biUnion, mem_range, F, mem_filter]
   refine ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ?_⟩
   set t : ℕ := (r i % 5).toNat; have hnn : 0 ≤ r i % 5 := emod_nonneg _ (by norm_num)
   have hlt : r i % 5 < 5 := emod_lt_of_pos _ (by norm_num)
   have ht : (t : ℤ) = r i % 5 := toNat_of_nonneg hnn
   exact ⟨t, by omega, hi, ⟨r i / 5, by linarith [emod_add_mul_ediv (r i) 5]⟩⟩
 have dI : ∑ t ∈ range 5, (F t).card = 5 := by
   rw [← card_biUnion cK, eO, h5]
 have pB : (∑ i ∈ F 0, root 6 (b i)) ≠ 0 := by
   intro h0
   have h3dvd : ∀ t ∈ range 5, 3 ∣ (F t).card := by
     intro t _
     have hpf_t : PFr (fun i => root 6 (b i)) (F t) := by
       intro x hx y hy hxy
       apply mP x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
       have hx' : v x = root 5 (t : ℤ) * root 6 (b x) := by
         rw [hrb x (mem_filter.mp hx).1, pow_one]
         congr 1; exact (rt_e (by norm_num) _ _).mpr (mem_filter.mp hx).2
       have hy' : v y = root 5 (t : ℤ) * root 6 (b y) := by
         rw [hrb y (mem_filter.mp hy).1, pow_one]
         congr 1; exact (rt_e (by norm_num) _ _).mpr (mem_filter.mp hy).2
       rw [hx', hy', ← mul_add, hxy, mul_zero]
     obtain ⟨m, hm, _⟩ := hS b (F t) hpf_t ((bI t).trans h0); exact ⟨m, hm⟩
   have h35 : 3 ∣ 5 := dI ▸ Finset.dvd_sum h3dvd; omega
 have cQ : ∀ t < 5, 1 ≤ (F t).card := by
   intro t _
   refine card_pos.mpr (nonempty_of_ne_empty ?_)
   intro hemp
   have hs := bI t; rw [hemp, sum_empty] at hs; exact pB hs.symm
 have pA : ∀ t < 5, (F t).card = 1 := by
   simp only [sum_range_succ, sum_range_zero, zero_add] at dI
   have := cQ 0 (by norm_num); have := cQ 1 (by norm_num)
   have := cQ 2 (by norm_num); have := cQ 3 (by norm_num); have := cQ 4 (by norm_num)
   intro t ht; interval_cases t <;> omega
 have hex : ∀ k : Fin 5, ∃ i, F k.val = {i} := fun k => card_eq_one.mp (pA k.val k.isLt)
 let f : Fin 5 → ι := fun k => Classical.choose (hex k)
 have hf : ∀ k : Fin 5, F k.val = {f k} := fun k => Classical.choose_spec (hex k)
 have BH : ∀ k : Fin 5, f k ∈ F k.val := fun k => by rw [hf k]; simp
 have hfb : ∀ k : Fin 5, root 6 (b (f k)) = root 6 (b (f 0)) := by
   intro k
   have hs := bI k.val; have h0f : F 0 = {f 0} := hf 0
   rw [hf k, h0f, sum_singleton, sum_singleton] at hs; exact hs
 refine ⟨w₀ * root 6 (b (f 0)), f, fun k => (mem_filter.mp (BH k)).1, ?_, ?_⟩
 · intro k₁ k₂ heq
   by_contra hne
   have hd := cK (mem_coe.mpr (mem_range.mpr k₁.isLt))
     (mem_coe.mpr (mem_range.mpr k₂.isLt)) (val_ne_of_ne hne)
   exact disjoint_left.mp hd (BH k₁) (heq ▸ BH k₂)
 · intro k
   have hkR : f k ∈ R := (mem_filter.mp (BH k)).1
   have hvk : v (f k) = root 5 (k.val : ℤ) * root 6 (b (f 0)) := by
     rw [hrb (f k) hkR, pow_one, hfb k]; congr 1
     exact (rt_e (by norm_num) _ _).mpr (mem_filter.mp (BH k)).2
   have huk : u (f k) = v (f k) * w₀ := by dsimp [v]; exact (div_mul_cancel₀ _ hw₀ne).symm
   rw [huk, hvk]; ring1

/-- The ten-term index type `Fin 5 × Bool`,
pairing each pentagonal mode `j : Fin 5` with `z_j` (`true`) and `(z_j)⁻¹` (`false`). -/
abbrev TenIdx : Type := Fin 5 × Bool
private def flip (p : TenIdx) : TenIdx := (p.1, !p.2)

/-- The ten complex terms `u(j, true) = exp(4πij/5) * z_j` and `u(j,
false) = exp(4πij/5) * (z_j)⁻¹`. -/
noncomputable def pentTerm (z : Fin 5 → ℂ) (p : TenIdx) : ℂ :=
  root 5 (2 * (p.1.val : ℤ)) * if p.2 then z p.1 else (z p.1)⁻¹

/-- Type `(5 + 5)`: the ten terms partition into two `μ₅`-cosets. -/
def IsFivePlusFive (z : Fin 5 → ℂ) : Prop :=
  ∃ (w₁ w₂ : ℂ) (e : Bool × Fin 5 ≃ TenIdx),
    (∀ k : Fin 5, pentTerm z (e (true, k)) = w₁ * root 5 (k.val : ℤ)) ∧
    (∀ k : Fin 5, pentTerm z (e (false, k)) = w₂ * root 5 (k.val : ℤ))

/-- Type `(2 + 2 + 2 + 2 + 2)`: the ten terms cancel in five opposite pairs `{u, -u}`. -/
def IsFiveTwoCycles (z : Fin 5 → ℂ) : Prop :=
  ∃ τ : TenIdx → TenIdx,
    (∀ p, τ p ≠ p) ∧ (∀ p, τ (τ p) = p) ∧ (∀ p, pentTerm z (τ p) + pentTerm z p = 0)
private lemma fl_i (p : TenIdx) : flip (flip p) = p := by
 rcases p with ⟨j, b⟩; cases b <;> rfl
private lemma zC (p : TenIdx) : flip p ≠ p := by
 rcases p with ⟨j, b⟩; cases b <;> simp [flip]
private lemma fl_b : Bijective flip :=
 ⟨Involutive.injective fl_i, Involutive.surjective fl_i⟩
private lemma j6 {z : Fin 5 → ℂ} (hz : ∀ j, z j ≠ 0) (p : TenIdx) :
   pentTerm z p * pentTerm z (flip p) = root 5 (4 * (p.1.val : ℤ)) := by
 rcases p with ⟨j, b⟩
 cases b <;> simp only [pentTerm, flip, Bool.not_true, Bool.not_false, false_eq_true, ↓reduceIte]
 · have h : (root 5 (2 * (j.val : ℤ)) * (z j)⁻¹) * (root 5 (2 * (j.val : ℤ)) * z j) =
       (root 5 (2 * (j.val : ℤ)) * root 5 (2 * (j.val : ℤ))) * ((z j)⁻¹ * z j) := by ring1
   rw [h, inv_mul_cancel₀ (hz j), mul_one, ← r_ad]; congr 1; ring1
 · have h : (root 5 (2 * (j.val : ℤ)) * z j) * (root 5 (2 * (j.val : ℤ)) * (z j)⁻¹) =
       (root 5 (2 * (j.val : ℤ)) * root 5 (2 * (j.val : ℤ))) * (z j * (z j)⁻¹) := by ring1
   rw [h, mul_inv_cancel₀ (hz j), mul_one, ← r_ad]; congr 1; ring1
private lemma hW (z : Fin 5 → ℂ) :
   (∑ p : TenIdx, pentTerm z p) = ∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) * (z j + (z j)⁻¹) := by
 rw [sum_prod_type]
 refine sum_congr rfl fun j _ => ?_
 simp [pentTerm, mul_add]
private lemma cZ (S : Finset TenIdx) :
   (S.image flip).card = S.card :=
 card_image_of_injective S fl_b.1
private lemma f9 {z : Fin 5 → ℂ} {N : ℕ} (hN : 0 < N)
   (aF : ∀ p : TenIdx, (pentTerm z p) ^ N = 1)
   {S1 S2 : Finset TenIdx} (cK : Disjoint S1 S2)
   (hc₁ : S1.card = 5) (hc₂ : S2.card = 5)
   (hpf1 : PFr (pentTerm z) S1) (hpf2 : PFr (pentTerm z) S2)
   (hsum1 : ∑ p ∈ S1, pentTerm z p = 0) (hsum2 : ∑ p ∈ S2, pentTerm z p = 0) :
   IsFivePlusFive z := by
 obtain ⟨w₁, f₁, hmem1, hinj1, hf₁⟩ := hY hN (fun p _ => aF p) hpf1 hc₁ hsum1
 obtain ⟨w₂, f₂, hmem2, hinj2, hf₂⟩ := hY hN (fun p _ => aF p) hpf2 hc₂ hsum2
 let g : Bool × Fin 5 → TenIdx := fun bk => if bk.1 then f₁ bk.2 else f₂ bk.2
 have hginj : Injective g := by
   rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ heq
   cases b₁ <;> cases b₂ <;> simp only [g, ↓reduceIte, false_eq_true] at heq
   · exact Prod.ext rfl (hinj2 heq)
   · exfalso; exact disjoint_left.mp cK (hmem1 k₂) (heq ▸ hmem2 k₁)
   · exfalso; exact disjoint_left.mp cK (hmem1 k₁) (heq ▸ hmem2 k₂)
   · exact Prod.ext rfl (hinj1 heq)
 have hcard_eq' : Fintype.card (Bool × Fin 5) = Fintype.card TenIdx := by
   simp [TenIdx, mul_comm]
 have hgbij : Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq'⟩
 exact ⟨w₁, w₂, ofBijective g hgbij, fun k => hf₁ k, fun k => hf₂ k⟩
private lemma hG {z : Fin 5 → ℂ} (hz : ∀ j, z j ≠ 0)
   (BA : ∀ p, ‖pentTerm z p‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) (f : Fin 3 → TenIdx)
   (hfj : Injective (fun k => (f k).1))
   (hfu : ∀ k : Fin 3, pentTerm z (f k) = w * root 3 (k.val : ℤ)) :
   (∑ k : Fin 3, pentTerm z (flip (f k)) ≠ 0) ∧
   (∀ q₁ q₂ : TenIdx, q₁.1 ≠ q₂.1 → pentTerm z q₁ + pentTerm z q₂ = 0 →
     (∀ k, (f k).1 ≠ q₁.1 ∧ (f k).1 ≠ q₂.1) →
     (∃ N : ℕ, 0 < N ∧ w ^ N = 1 ∧ (pentTerm z q₁) ^ N = 1) →
     (∑ k : Fin 3, pentTerm z (flip (f k))) +
       pentTerm z (flip q₁) + pentTerm z (flip q₂) ≠ 0) := by
 have cY : w ≠ 0 := fun h => by simp [h] at hw
 have hfl : ∀ k, pentTerm z (flip (f k)) = w⁻¹ * root 3 (-k.val) * root 5 (4 * (f k).1.val) :=
   fun k => mul_left_cancel₀ (mul_ne_zero cY (r_n0 3 k.val)) <| by
     rw [← hfu k, j6 hz (f k), hfu k,
       show w * root 3 k.val * (w⁻¹ * root 3 (-k.val) * root 5 (4 * (f k).1.val)) =
         (w * w⁻¹) * (root 3 k.val * root 3 (-k.val)) * root 5 (4 * (f k).1.val) by ring1,
       mul_inv_cancel₀ cY, ← r_ad, add_neg_cancel, r_0, one_mul, one_mul]
 have mZ : ∀ a b : Fin 3, a ≠ b → root 5 (4 * (f a).1.val) ≠ root 5 (4 * (f b).1.val) :=
   fun a b hab h => hab <| hfj <| Fin.ext <| by
     rcases (rt_e (by norm_num) _ _).mp h with ⟨m, hm⟩
     have hm' : 4 * ((f a).1.val : ℤ) = 4 * ((f b).1.val : ℤ) + 5 * m :=
       by push_cast at hm; linarith
     have : ((f a).1.val : ℤ) < 5 := by exact_mod_cast (f a).1.isLt
     have : ((f b).1.val : ℤ) < 5 := by exact_mod_cast (f b).1.isLt
     exact_mod_cast (show ((f a).1.val : ℤ) = (f b).1.val by omega)
 refine ⟨fun hsum => ?_, fun q₁ q₂ _ hqsum _ ⟨N, hN, hwN, hqN⟩ aM => ?_⟩
 · rw [Fin.sum_univ_three] at hsum
   rcases u3_0 (BA _) (BA _) (BA _) hsum with ⟨h1, _⟩|⟨h1, _⟩ <;>
     (rw [hfl 0, hfl 1] at h1; simp only [val_zero, val_one, cast_eq_zero,
       cast_one, neg_zero, r_0, mul_one] at h1;
      have hp3 := congr_arg (· ^ 3) (mul_left_cancel₀ (inv_ne_zero cY)
        (by simpa only [mul_assoc] using h1));
      have hr3a : root 3 (-1 : ℤ) ^ 3 = 1 := by rw [r_pw]; exact (rt1 (by norm_num) _).mpr ⟨-1,
        by norm_num⟩
      rw [mul_pow, hr3a, one_mul, mul_pow, r_ps (by norm_num) _, mul_one, r_pw, r_pw,
                                                     rt_e (by norm_num)] at hp3;
      rcases hp3 with ⟨m, hm⟩;
      have : 12 * ((f 1).1.val : ℤ) = 12 * ((f 0).1.val : ℤ) + 5 * m :=
        by push_cast at hm; linarith
      have := (f 0).1.isLt; have := (f 1).1.isLt
      have he01 : (f 0).1 = (f 1).1 := Fin.ext (by omega); exact absurd (hfj he01) (by norm_num))
 · set y := w * pentTerm z (flip q₁)
   have hq2 : w * pentTerm z (flip q₂) = -y * root 5 (4 * ((q₂.1.val : ℤ) - q₁.1.val)) := by
     have hq1ne : pentTerm z q₁ ≠ 0 := fun h => by simpa [h] using BA q₁
     apply mul_left_cancel₀ hq1ne
     have hp2 := j6 hz q₂
     rw [show pentTerm z q₂ = -pentTerm z q₁ by linear_combination hqsum] at hp2
     calc pentTerm z q₁ * (w * pentTerm z (flip q₂))
         = -(w * (-pentTerm z q₁ * pentTerm z (flip q₂))) := by ring1
       _ = -(w * (root 5 (4 * q₁.1.val) * root 5 (4 * ((q₂.1.val : ℤ) - q₁.1.val)))) := by
           rw [hp2, ← r_ad]; congr 3; ring1
       _ = _ := by rw [← j6 hz q₁]; dsimp [y]; ring1
   have hyN : y ^ (15 * N) = 1 := by
     have hf1 := congr_arg (· ^ (5 * N)) (j6 hz q₁)
     rw [mul_pow, show (pentTerm z q₁) ^ (5 * N) = ((pentTerm z q₁) ^ N) ^ 5 by rw [mul_comm,
         pow_mul],
       hqN, one_pow, one_mul, pow_mul (root 5 _), r_ps (by norm_num), one_pow] at hf1
     dsimp [y]; rw [mul_pow, show 15 * N = N * 15 by ring1, pow_mul, hwN, one_pow, one_mul,
       show N * 15 = 5 * N * 3 by ring1, pow_mul, hf1, one_pow]
   obtain ⟨a, M, ha1, hM, hcop, bB⟩ :=
     j4 (by positivity : 0 < 15 * N) prime_three ⟨5 * N, by ring1⟩
   obtain ⟨M', hM'⟩ : 5 ∣ M := ((by norm_num : Coprime 5 3).pow_right a).dvd_of_dvd_mul_left
     (bB ▸ ⟨3 * N, by ring1⟩)
   have mC : Coprime 3 (2 * M) := Coprime.mul_right (by norm_num) hcop
   obtain ⟨ky, _, hky⟩ := f8 (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) a)
     (by omega : 0 < 2 * M)) (by rw [show 3 ^ a * (2 * M) = 15 * N * 2 by linarith,
       pow_mul, hyN, one_pow])
   obtain ⟨u₀, v₀, _, hsp⟩ := e5 (pow_pos (by norm_num : 0 < 3) a) (by omega)
     (mC.pow_left a)
   set B : ℕ := 3 ^ (a - 1)
   have hA : 3 ^ a = B * 3 := by dsimp [B]; rw [← pow_succ]; congr 1; omega
   have hr3 : ∀ t : ℤ, root 3 t = root (3 ^ a) (t * B) := fun t => by
     rw [hA, mul_comm t B]; exact (rml (pow_pos (by norm_num : 0 < 3) (a - 1)).ne' 3 t).symm
   have hr5 : ∀ t : ℤ, root 5 t = root (2 * M) ((2 * M' : ℕ) * t) := fun t => by
     rw [show 2 * M = 2 * M' * 5 by linarith]; exact (rml (by omega) 5 t).symm
   let rF : Fin 5 → ℤ := ![0, -B, -2 * B, u₀ * ky, u₀ * ky]
   let bF : Fin 5 → ℤ := ![(2 * M' : ℕ) * (4 * (f 0).1.val), (2 * M' : ℕ) * (4 * (f 1).1.val),
     (2 * M' : ℕ) * (4 * (f 2).1.val), v₀ * ky,
     v₀ * ky + M + (2 * M' : ℕ) * (4 * ((q₂.1.val : ℤ) - q₁.1.val))]
   have hsl := j5 univ prime_three ha1 (by omega) mC rF bF <| by
     have hw5 := congr_arg (w * ·) aM
     simp only [mul_zero, Fin.sum_univ_three, hfl, mul_add, hq2, ← mul_assoc,
       mul_inv_cancel₀ cY, one_mul, val_zero, val_one, val_two,
       cast_eq_zero, cast_one, cast_ofNat, neg_zero] at hw5
     rw [sum_univ_five, ← hw5]; dsimp [rF, bF]
     simp only [show w * pentTerm z (flip q₁) = y from rfl]
     rw [hky, hsp, hr3 0, hr3 (-1), hr3 (-2), hr5, hr5, hr5, hr5]
     simp only [zero_mul, neg_mul, one_mul, r_ad, k5 hM, Nat.cast_mul, cast_ofNat]; ring1
   let dv : Fin 3 → Prop := fun t => (3 ^ a : ℤ) ∣ u₀ * ky - (0 + -(t.val : ℤ) * B)
   have nL : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → ¬ (dv t₁ ∧ dv t₂) := fun t₁ t₂ hne ⟨d₁, d₂⟩ => hne <| by
     rcases dvd_sub d₂ d₁ with ⟨q, hq⟩
     have hA' : ((3 ^ a : ℕ) : ℤ) = (B : ℤ) * 3 := by exact_mod_cast hA
     rw [show (3 : ℤ) ^ a = ((3 ^ a : ℕ) : ℤ) by push_cast; rfl, hA'] at hq
     have := mul_right_cancel₀ (by positivity : (B : ℤ) ≠ 0)
       (show ((t₂.val : ℤ) - t₁.val) * B = 3 * q * B by linarith)
     have := t₁.isLt; have := t₂.isLt; exact Fin.ext (by omega)
   obtain ⟨t₁, t₂, htne, hn₁, hn₂⟩ : ∃ t₁ t₂ : Fin 3, t₁ ≠ t₂ ∧ ¬ dv t₁ ∧ ¬ dv t₂ := by
     by_cases h0 : dv 0
     · exact ⟨1, 2, by omega, fun h => nL 0 1 (by omega) ⟨h0, h⟩,
         fun h => nL 0 2 (by omega) ⟨h0, h⟩⟩
     · by_cases h1 : dv 1
       · exact ⟨0, 2, by omega, h0, fun h => nL 1 2 (by omega) ⟨h1, h⟩⟩
       · exact ⟨0, 1, by omega, h0, h1⟩
   have aQ : ∀ t : Fin 3, ¬ dv t → root 5 (4 * (f t).1.val) =
       ∑ i : Fin 5 with (3 ^ a : ℤ) ∣ rF i - 0, root (2 * M) (bF i) := fun t hnd => by
     have h0t := hsl 0 (-(t.val : ℤ)); simp only [cast_ofNat] at h0t; rw [← h0t]
     have jA : univ.filter (fun i : Fin 5 => (3 ^ a : ℤ) ∣ rF i - (0 + -(t.val : ℤ) * (3 ^ (a -
       1) : ℤ))) =
         {⟨t.val, by omega⟩} := by
       ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, ext_iff]
       have hA' : (3 ^ a : ℤ) = (B : ℤ) * 3 := by exact_mod_cast hA
       have hB0 : (0 : ℤ) < (B : ℤ) := by positivity
       have kS : (3 : ℤ) ^ (a - 1) = (B : ℤ) := by simp [B]
       have hnb : ∀ x : ℤ, -3 * (B : ℤ) < x → x < 3 * (B : ℤ) → x ≠ 0 → ¬ (3 ^ a : ℤ) ∣ x :=
         fun x h1 h2 hx hd => hx (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by linarith,
                                                                                by linarith⟩))
       have h13 : ¬ dv t → ∀ i : Fin 5,
         ((3 ^ a : ℤ) ∣ rF i - (0 + -(t.val : ℤ) * (3 ^ (a - 1) : ℤ))) ↔ i.val = t.val := by
         intro hnd' i; rw [kS, zero_add]
         fin_cases i <;> fin_cases t
         all_goals dsimp only [dv, rF, isValue, val_zero, val_one, val_two,
           cons_val_zero, cons_val_one] at hnd' ⊢
         all_goals first
           | exact ⟨fun _ => rfl, fun _ => ⟨0, by push_cast; ring1⟩⟩
           | exact ⟨fun h => (hnd' (by rwa [zero_add])).elim, fun h => nomatch h⟩
           | exact ⟨fun h => (hnb _ (by push_cast; linarith) (by push_cast; linarith)
               (by push_cast; linarith) h).elim, fun h => nomatch h⟩
       exact h13 hnd i
     rw [jA, sum_singleton]
     rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2) with rfl|rfl|rfl <;> exact hr5 _
   exact mZ t₁ t₂ htne ((aQ t₁ hn₁).trans (aQ t₂ hn₂).symm)
private lemma upgrade_pow_sixty {z : Fin 5 → ℂ}
   {R : Finset TenIdx} {τ : TenIdx → TenIdx}
   (hz0 : ∀ j, z j ≠ 0)
   (BA : ∀ x : TenIdx, ‖pentTerm z x‖ = 1)
   (hpf : PFr (pentTerm z) R)
   (hsumR : ∑ x ∈ R, pentTerm z x = 0)
   (hτ : ∀ x ∈ (univ : Finset TenIdx) \ R,
     τ x ∈ (univ : Finset TenIdx) \ R ∧ τ x ≠ x ∧ τ (τ x) = x ∧
     pentTerm z (τ x) + pentTerm z x = 0)
   (hτ_card_even : ∀ D : Finset TenIdx, D ⊆ univ \ R → (∀ x ∈ D, τ x ∈ D) → D.card % 2 = 0)
   (hRne : R.Nonempty)
   (hR60 : ∀ x ∈ R, (pentTerm z x) ^ 60 = 1) :
   ∀ j : Fin 5, (z j) ^ 60 = 1 := by
 have mI : 6 ≤ R.card := by
   have hne124 := h8 (fun x _ => BA x) hpf hsumR
   have hev : (univ \ R).card % 2 = 0 :=
     hτ_card_even (univ \ R) Finset.Subset.rfl (fun x hx => (hτ x hx).1)
   have fO : R.card + (univ \ R).card = 10 := by
     have := Finset.card_sdiff_add_card_eq_card (subset_univ R)
     rw [show (univ : Finset TenIdx).card = 10 by simp [TenIdx]] at this
     omega
   have aE : 0 < R.card := card_pos.mpr hRne; omega
 have BF : ∀ j : Fin 5, ∀ b : Bool, (pentTerm z (j, b)) ^ 60 = 1 ↔ (z j) ^ 60 = 1 := by
   intro j b
   have hxi60 : (root 5 (2 * (j.val : ℤ))) ^ 60 = 1 := by
     rw [show (60 : ℕ) = 5 * 12 by norm_num, pow_mul, r_ps (by norm_num : 5 ≠ 0), one_pow]
   cases b <;> simp [pentTerm, mul_pow, hxi60, inv_pow]
 by_contra hnotall
 have hex : ∃ j1 : Fin 5, (z j1) ^ 60 ≠ 1 := by
   by_contra h; exact hnotall fun j => not_not.mp fun hn => h ⟨j, hn⟩
 obtain ⟨j1, hj₁⟩ := hex; have kE : (j1, true) ∈ univ \ R :=
   mem_sdiff.mpr ⟨mem_univ _, fun h => hj₁ ((BF j1 true).mp (hR60 _ h))⟩
 have kD : (j1, false) ∈ univ \ R :=
   mem_sdiff.mpr ⟨mem_univ _, fun h => hj₁ ((BF j1 false).mp (hR60 _ h))⟩
 set p₂ : TenIdx := τ (j1, true); set q₂ : TenIdx := τ (j1, false)
 have hp₂_spec := hτ (j1, true) kE; have hq₂_spec := hτ (j1, false) kD
 have hp₂_ne_j₁ : p₂.1 ≠ j1 := by
   intro heq
   have hp₂_eq : p₂ = (j1, false) := by
     rcases hp₂ : p₂ with ⟨jp, bp⟩
     rw [hp₂] at heq; dsimp only at heq; subst heq; cases bp
     · rfl
     · exact absurd hp₂ hp₂_spec.2.1
   have hs := hp₂_spec.2.2.2; change pentTerm z p₂ + pentTerm z (j1, true) = 0 at hs
   rw [hp₂_eq] at hs; simp only [pentTerm, ↓reduceIte, ← mul_add] at hs
   have hzz : (z j1)⁻¹ + z j1 = 0 := (mul_eq_zero.mp hs).resolve_left (r_n0 _ _)
   have hsq : (z j1) ^ 2 = -1 := by
     have := congr_arg (· * z j1) hzz
     rw [add_mul, inv_mul_cancel₀ (hz0 j1), zero_mul] at this; linear_combination this
   apply hj₁
   rw [show (60 : ℕ) = 2 * 30 by norm_num, pow_mul, hsq]; norm_num
 have hq₂_ne_j₁ : q₂.1 ≠ j1 := by
   intro heq
   have hq₂_eq : q₂ = (j1, true) := by
     rcases hq₂ : q₂ with ⟨jq, bq⟩
     rw [hq₂] at heq; dsimp only at heq; subst heq; cases bq
     · exact absurd hq₂ hq₂_spec.2.1
     · rfl
   have : τ q₂ = p₂ := by rw [hq₂_eq]
   rw [hq₂_spec.2.2.1] at this; exact hp₂_ne_j₁ (by rw [← this])
 have hp₂_ne_q₂_fst : p₂.1 ≠ q₂.1 := by
   intro heq
   have hq₂_fl : q₂ = flip p₂ := by
     rcases hp₂ : p₂ with ⟨jp, bp⟩; rcases hq₂ : q₂ with ⟨jq, bq⟩
     rw [hq₂] at heq; dsimp only at heq; subst heq
     by_cases hb : bp = bq
     · subst hb
       have : τ p₂ = τ q₂ := congr_arg τ (by rw [hp₂, hq₂]; simp [hp₂])
       change τ (τ (j1, true)) = τ (τ (j1, false)) at this
       rw [hp₂_spec.2.2.1, hq₂_spec.2.2.1] at this; simp at this
     · cases bp <;> cases bq <;> simp_all [flip]
   have e1 : pentTerm z p₂ = -pentTerm z (j1, true) := by linear_combination hp₂_spec.2.2.2
   have e2 : pentTerm z (flip p₂) = -pentTerm z (j1, false) := by
     rw [← hq₂_fl]; linear_combination hq₂_spec.2.2.2
   have aP : pentTerm z p₂ * pentTerm z (flip p₂) =
       pentTerm z (j1, true) * pentTerm z (j1, false) := by rw [e1, e2]; ring1
   rw [j6 hz0 p₂, show (j1, false) = flip (j1, true) from rfl,
     j6 hz0 (j1, true), rt_e (by norm_num)] at aP
   rcases aP with ⟨m, hm⟩
   dsimp only at hm; have := p₂.1.isLt; have := j1.isLt; exact hp₂_ne_j₁ (Fin.ext (by omega))
 have hp₂_not60 : (z p₂.1) ^ 60 ≠ 1 := by
   intro h1
   have hu1 : (pentTerm z p₂) ^ 60 = 1 := (BF p₂.1 p₂.2).mpr h1
   have heq : pentTerm z (j1, true) = -pentTerm z p₂ := by linear_combination hp₂_spec.2.2.2
   have hj1 : (pentTerm z (j1, true)) ^ 60 = 1 := by rw [heq, neg_pow, hu1]; norm_num
   exact hj₁ ((BF j1 true).mp hj1)
 have hq₂_not60 : (z q₂.1) ^ 60 ≠ 1 := by
   intro h1
   have hu1 : (pentTerm z q₂) ^ 60 = 1 := (BF q₂.1 q₂.2).mpr h1
   have heq : pentTerm z (j1, false) = -pentTerm z q₂ := by linear_combination hq₂_spec.2.2.2
   have hj1 : (pentTerm z (j1, false)) ^ 60 = 1 := by rw [heq, neg_pow, hu1]; norm_num
   exact hj₁ ((BF j1 false).mp hj1)
 let bad : Finset TenIdx :=
   {(j1, true), (j1, false), (p₂.1, true), (p₂.1, false), (q₂.1, true), (q₂.1, false)}
 have fU : bad.card = 6 := by
   dsimp only [bad]; rw [card_insert_of_notMem (by simp [Ne.symm hp₂_ne_j₁, Ne.symm hq₂_ne_j₁]),
       card_insert_of_notMem (by simp [Ne.symm hp₂_ne_j₁, Ne.symm hq₂_ne_j₁]),
       card_insert_of_notMem (by simp [hp₂_ne_q₂_fst]),
       card_insert_of_notMem (by simp [hp₂_ne_q₂_fst]),
       card_insert_of_notMem (by simp),
       card_singleton]
 have fT : Disjoint bad R := by
   refine disjoint_left.mpr fun x hx hxR => ?_
   have h60 := (BF x.1 x.2).mp (hR60 x hxR); simp only [bad, mem_insert, mem_singleton] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
   · exact hj₁ h60
   · exact hj₁ h60
   · exact hp₂_not60 h60
   · exact hp₂_not60 h60
   · exact hq₂_not60 h60
   · exact hq₂_not60 h60
 have hle10 : (bad ∪ R).card ≤ 10 := (card_le_card (subset_univ _)).trans (by simp [TenIdx])
 rw [card_union_of_disjoint fT, fU] at hle10; omega
private lemma m6 {z : Fin 5 → ℂ} {A M : ℕ} {ru bu : TenIdx → ℤ}
   (hz0 : ∀ j, z j ≠ 0) (hA : 0 < A) (heu : ∀ x, pentTerm z x = root A (ru x) * root M (bu x))
   (hfl : ∀ x, (A : ℤ) ∣ ru (flip x) + ru x) {c₁ c₂ : ℂ} {y₁ y₂ : TenIdx}
   (hb₁ : c₁ = root M (bu y₁)) (hf₁ : c₂ = root M (bu (flip y₁)))
   (hb₂ : c₁ = root M (bu y₂)) (hf₂ : c₂ = root M (bu (flip y₂))) : y₁.1 = y₂.1 := by
 have hp : ∀ y, root 5 (4 * (y.1.val : ℤ)) = root M (bu y) * root M (bu (flip y)) := fun y => by
   rw [← j6 hz0 y, heu y, heu (flip y), mul_mul_mul_comm, ← r_ad,
     (rt1 hA _).mpr (by rw [add_comm]; exact hfl y), one_mul]
 rcases (rt_e (by norm_num) _ _).mp ((hp y₁).trans
   (by rw [← hb₁, ← hf₁, hb₂, hf₂, ← hp y₂])) with ⟨q, hq⟩
 have := y₁.1.isLt; have := y₂.1.isLt; exact Fin.ext (by omega)
private lemma g6 {d : ℤ} {ru : TenIdx → ℤ} (hfl : ∀ w, d ∣ ru (flip w) + ru w)
   (r₀ : ℤ) : (univ.filter (fun y : TenIdx => d ∣ ru y - r₀)).image flip =
     univ.filter (fun y : TenIdx => d ∣ ru y - -r₀) := by
 ext y; simp only [mem_image, mem_filter, mem_univ, true_and]
 exact ⟨fun ⟨w, hw,
   he⟩ => he ▸ by have := dvd_sub (hfl w) hw; rwa [show ru (flip w) + ru w - (ru w - r₀) =
   ru (flip w) - -r₀ by ring1] at this,
   fun hy => ⟨flip y,
     by have := dvd_sub (hfl y) hy; rwa [show ru (flip y) + ru y - (ru y - -r₀) = ru (flip y) -
     r₀ by ring1] at this,
     fl_i y⟩⟩
private lemma e6 {p a : ℕ} (hp : 0 < p) (ha : 1 ≤ a) (ru : TenIdx → ℤ) (r₀ : ℤ) :
   Set.PairwiseDisjoint (↑(range p)) (fun t : ℕ =>
     univ.filter (fun y : TenIdx => (p : ℤ) ^ a ∣ ru y - (r₀ + (t : ℤ) * (p : ℤ) ^ (a - 1)))) := by
 have hA : (p : ℤ) ^ a = (p : ℤ) ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
 have hB : (p : ℤ) ^ (a - 1) ≠ 0 := pow_ne_zero _ (by positivity)
 intro t₁ ht₁ t₂ ht₂ hne; simp only [mem_coe, mem_range] at ht₁ ht₂
 refine disjoint_left.mpr fun y h₁ h₂ => hne ?_
 rcases dvd_sub (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 with ⟨q, hq⟩
 rw [hA] at hq; have hq' : (t₂ : ℤ) - t₁ = p * q := mul_right_cancel₀ hB (by linarith)
 have := Int.eq_zero_of_abs_lt_dvd ⟨q, hq'⟩ (abs_lt.mpr ⟨by omega, by omega⟩); omega
private lemma m5 {R F : Finset TenIdx} {τ : TenIdx → TenIdx}
   (hev : ∀ D ⊆ univ \ R, (∀ x ∈ D, τ x ∈ D) → D.card % 2 = 0)
   (hFτ : ∀ x ∈ F \ R, τ x ∈ F \ R) {y : TenIdx} (hF : F = {y}) : y ∈ R := by
 by_contra hn
 have h := hev (F \ R) (fun w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩) hFτ
 rw [show F \ R = {y} by rw [hF]; ext w; simp only [mem_sdiff, mem_singleton,
                          and_iff_left_iff_imp]; exact fun e => e.symm ▸ hn,
   card_singleton] at h; omega
private lemma reduced_kill_p3 {z : Fin 5 → ℂ} {R : Finset TenIdx} {τ : TenIdx → TenIdx}
   {a M : ℕ} {ru bu : TenIdx → ℤ} (hz0 : ∀ j, z j ≠ 0)
   (hτ_ev : ∀ D ⊆ univ \ R, (∀ x ∈ D, τ x ∈ D) → D.card % 2 = 0)
   (BE : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧ S.card ≤ 5)
   (aS : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S \ R, τ x ∈ S \ R) → (∀ x ∈ S.image flip \ R, τ x ∈ S.image flip \ R) →
     (S ∩ R).Nonempty → (∑ x ∈ S ∩ R, pentTerm z x) = 0 →
     (∑ x ∈ S.image flip ∩ R, pentTerm z x) = 0 → False)
   (hM : 0 < M) (hcop : Coprime 3 M)
   (heu : ∀ x, pentTerm z x = root (3 ^ a) (ru x) * root M (bu x))
   (hsl : ∀ r₀ k : ℤ, (∑ i ∈ R with (3 : ℤ) ^ a ∣ ru i - (r₀ + k * (3 : ℤ) ^ (a - 1)),
     root M (bu i)) = ∑ i ∈ R with (3 : ℤ) ^ a ∣ ru i - r₀, root M (bu i))
   (hfl : ∀ x, (3 : ℤ) ^ a ∣ ru (flip x) + ru x)
   (hFU_τ : ∀ r₀, ∀ x ∈ univ.filter (fun y => (3 : ℤ) ^ a ∣ ru y - r₀) \ R,
     τ x ∈ univ.filter (fun y => (3 : ℤ) ^ a ∣ ru y - r₀) \ R)
   (aL : ∀ r₀, (∑ y ∈ R with (3 : ℤ) ^ a ∣ ru y - r₀, root M (bu y)) = 0 →
     (∑ y ∈ univ.filter (fun w => (3 : ℤ) ^ a ∣ ru w - r₀) ∩ R, pentTerm z y) = 0)
   {x : TenIdx} (hxR : x ∈ R) : (3 : ℤ) ^ (a - 1) ∣ ru x := by
 rcases le_or_gt a 1 with ha1|ha2
 · rw [Nat.sub_eq_zero_of_le ha1, pow_zero]; exact one_dvd _
 by_contra hnd
 set B : ℤ := (3 : ℤ) ^ (a - 1)
 have hA : (3 : ℤ) ^ a = B * 3 := by dsimp [B]; rw [← pow_succ]; congr 1; omega
 let FU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun y => (3 : ℤ) ^ a ∣ ru y - r₀)
 let CU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun y => B ∣ ru y - r₀)
 let fib : ℤ → ℂ := fun r₀ => ∑ y ∈ R with (3 : ℤ) ^ a ∣ ru y - r₀, root M (bu y)
 have aN : ∀ r₀, (FU r₀).image flip = FU (-r₀) := g6 hfl
 have BG : ∀ r₀,
   (CU r₀).image flip = CU (-r₀) := g6 (fun w => dvd_trans (pow_dvd_pow 3 (sub_le a 1)) (hfl w))
 have hFR : ∀ r₀, R.filter (fun y => (3 : ℤ) ^ a ∣ ru y - r₀) = FU r₀ ∩ R := fun r₀ => by
   ext y; simp [FU, and_comm]
 have bK : ∀ r₀, ¬ B ∣ r₀ → Disjoint (CU r₀) ((CU r₀).image flip) := fun r₀ hn => by
   rw [BG]; refine disjoint_left.mpr fun y h₁ h₂ => hn ?_
   exact (Coprime.isCoprime ((by norm_num : Coprime 3 2).pow_left (a - 1))).dvd_of_dvd_mul_left
     (by have := dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2; rwa [show ru y - -r₀ - (ru y -
          r₀) = 2 * r₀ by ring1] at this)
 have eG : ∀ r₀, ¬ B ∣ r₀ → fib r₀ ≠ 0 → False := fun r₀ hn gS => by
   obtain ⟨hCinj, hCle5⟩ := BE (CU r₀) (bK r₀ hn)
   have aE : ∀ t : ℕ, t < 3 → 1 ≤ (FU (r₀ + (t : ℤ) * B) ∩ R).card := fun t _ =>
     card_pos.mpr (nonempty_of_ne_empty fun he =>
       gS ((hsl r₀ _).symm.trans (by rw [hFR, he, sum_empty])))
   have dX : ∀ t : ℕ, FU (r₀ + (t : ℤ) * B) ⊆ CU r₀ := fun t y hy => by
     rcases (mem_filter.mp hy).2 with ⟨q, hq⟩
     exact mem_filter.mpr ⟨mem_univ _, ⟨t + 3 * q, by rw [hA] at hq; linarith⟩⟩
   have hdj3 := e6 (by norm_num : 0 < 3) (by omega : 1 ≤ a) ru r₀
   have aM : ∑ t ∈ range 3, (FU (r₀ + (t : ℤ) * B)).card ≤ 5 := by
     change ∑ t ∈ range 3,
       (univ.filter (fun y => (3 : ℤ) ^ a ∣ ru y - (r₀ + t * (3 : ℤ) ^ (a - 1)))).card ≤ 5
     have hcb := card_biUnion (t := fun t : ℕ => FU (r₀ + t * B)) hdj3
     exact hcb ▸ (card_le_card (biUnion_subset.mpr fun t _ => dX t)).trans hCle5
   simp only [sum_range_succ, sum_range_zero, zero_add] at aM
   let c : ℕ → ℕ := fun t => (FU (r₀ + (t : ℤ) * B)).card
   have aH : ∀ t < 3, 1 ≤ c t := fun t ht => (aE t ht).trans (card_le_card inter_subset_left)
   have aQ : ∀ t < 3, c t = 1 → ∃ y ∈ FU (r₀ + (t : ℤ) * B),
       fib r₀ = root M (bu y) ∧ fib (-r₀) = root M (bu (flip y)) := fun t ht h1 => by
     obtain ⟨y, hy⟩ := card_eq_one.mp h1; have hyR := m5 hτ_ev (hFU_τ _) hy
     have hflF : FU (-r₀ + -(t : ℤ) * B) = {flip y} := by
       rw [show -r₀ + -(t : ℤ) * B = -(r₀ + (t : ℤ) * B) by ring1, ← aN, hy,
         image_singleton]
     have hflR := m5 hτ_ev (hFU_τ _) hflF
     refine ⟨y, by simp [hy], ?_, ?_⟩
     · dsimp [fib, B]; rw [← hsl r₀ t]; rw [hFR, hy, inter_eq_left.mpr (by simp [hyR]),
         sum_singleton]
     · dsimp [fib, B]; rw [← hsl (-r₀) (-t)]; rw [hFR, hflF,
         inter_eq_left.mpr (by simp [hflR]), sum_singleton]
   have gR : ∀ t₁ < 3, ∀ t₂ < 3, c t₁ = 2 → c t₂ = 1 → False := fun t₁ ht₁ t₂ ht₂ h2 h1 => by
     obtain ⟨y₂, _, hf2, _⟩ := aQ t₂ ht₂ h1
     have hev := hτ_ev (FU (r₀ + (t₁ : ℤ) * B) \ R) (fun y hy => mem_sdiff.mpr
       ⟨mem_univ _, (mem_sdiff.mp hy).2⟩) (hFU_τ _)
     have hcd := card_inter_add_card_sdiff (FU (r₀ + (t₁ : ℤ) * B)) R; have := aE t₁ ht₁
     have aB := eq_of_subset_of_card_le
       (inter_subset_left (s₁ := FU (r₀ + (t₁ : ℤ) * B)) (s₂ := R)) (by
         dsimp only [c] at h2; omega)
     obtain ⟨y₁, y₁', hne, mM⟩ := card_eq_two.mp h2
     have hf1 : fib r₀ = root M (bu y₁) + root M (bu y₁') := by
       dsimp [fib, B]; rw [← hsl r₀ t₁]; rw [hFR, aB, mM, sum_pair hne]
     exact j7 hM (fun h3 =>
       prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3))
       _ _ _ (hf1.symm.trans hf2)
   have := aH 0 (by omega); have := aH 1 (by omega); have := aH 2 (by omega)
   obtain ⟨t₁, t₂, ht₁, ht₂, htne, h1, h2⟩ :
       ∃ t₁ t₂, t₁ < 3 ∧ t₂ < 3 ∧ t₁ ≠ t₂ ∧ c t₁ = 1 ∧ c t₂ = 1 := by
     change c 0 + c 1 + c 2 ≤ 5 at aM
     by_cases e : (c 0 = 2 ∧ c 2 = 1) ∨ (c 1 = 2 ∧ c 0 = 1) ∨ (c 0 = 2 ∧ c 1 = 1)
     · rcases e with ⟨p, q⟩|⟨p, q⟩|⟨p, q⟩
       · exact (gR 0 (by omega) 2 (by omega) p q).elim
       · exact (gR 1 (by omega) 0 (by omega) p q).elim
       · exact (gR 0 (by omega) 1 (by omega) p q).elim
     · rcases (by omega : (c 0 = 1 ∧ c 1 = 1) ∨ (c 0 = 1 ∧ c 2 = 1) ∨ (c 1 = 1 ∧ c 2 = 1))
         with h|h|h
       · exact ⟨0, 1, by omega, by omega, by omega, h.1, h.2⟩
       · exact ⟨0, 2, by omega, by omega, by omega, h.1, h.2⟩
       · exact ⟨1, 2, by omega, by omega, by omega, h.1, h.2⟩
   obtain ⟨y₁, hy1, hb₁, hf₁⟩ := aQ t₁ ht₁ h1; obtain ⟨y₂, hy2, hb₂, hf₂⟩ := aQ t₂ ht₂ h2
   have mM := hCinj y₁ (dX t₁ hy1) y₂ (dX t₂ hy2)
     (m6 hz0 (pow_pos (by norm_num) a) heu hfl hb₁ hf₁ hb₂ hf₂)
   exact disjoint_left.mp (hdj3 (mem_range.mpr ht₁) (mem_range.mpr ht₂) htne)
     hy1 (mM ▸ hy2)
 by_cases hf1 : fib (ru x) = 0
 · by_cases hf2 : fib (-ru x) = 0
   · have aB : ∀ r₀, FU r₀ ⊆ CU r₀ := fun r₀ y hy => mem_filter.mpr
       ⟨mem_univ _, dvd_trans (pow_dvd_pow 3 (sub_le a 1)) (mem_filter.mp hy).2⟩
     exact aS (FU (ru x))
       ((bK _ hnd).mono (aB _) (by rw [aN, BG]; exact aB _))
       (hFU_τ _) (by rw [aN]; exact hFU_τ _)
       ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, hxR⟩⟩
       (aL _ hf1) (by rw [aN]; exact aL _ hf2)
   · exact eG (-ru x) (by simpa using hnd) hf2
 · exact eG (ru x) hnd hf1
private lemma reduced_kill_p5 {z : Fin 5 → ℂ} {N : ℕ} {R : Finset TenIdx} {τ : TenIdx → TenIdx}
   {a M : ℕ} {ru bu : TenIdx → ℤ} {u₀ v₀ : ℤ} (hpf : PFr (pentTerm z) R)
   (hτ : ∀ x ∈ univ \ R,
     τ x ∈ univ \ R ∧ τ x ≠ x ∧ τ (τ x) = x ∧ pentTerm z (τ x) + pentTerm z x = 0)
   (hτ_ev : ∀ D ⊆ univ \ R, (∀ x ∈ D, τ x ∈ D) → D.card % 2 = 0)
   (BE : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧ S.card ≤ 5)
   (aS : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S \ R, τ x ∈ S \ R) → (∀ x ∈ S.image flip \ R, τ x ∈ S.image flip \ R) →
     (S ∩ R).Nonempty → (∑ x ∈ S ∩ R, pentTerm z x) = 0 →
     (∑ x ∈ S.image flip ∩ R, pentTerm z x) = 0 → False)
   (hM : 0 < M) (hcop : Coprime 5 M) (bB : 20 * N = 5 ^ a * M)
   (huv0 : u₀ * (M : ℤ) + v₀ * ↑(5 ^ a) = 1)
   (heu : ∀ x, pentTerm z x = root (5 ^ a) (ru x) * root M (bu x))
   (hsum' : ∑ x ∈ R, root (5 ^ a) (ru x) * root M (bu x) = 0)
   (hsl : ∀ r₀ k : ℤ, (∑ i ∈ R with (5 : ℤ) ^ a ∣ ru i - (r₀ + k * (5 : ℤ) ^ (a - 1)),
     root M (bu i)) = ∑ i ∈ R with (5 : ℤ) ^ a ∣ ru i - r₀, root M (bu i))
   (aA : ∀ x y, pentTerm z y + pentTerm z x = 0 → (5 : ℤ) ^ a ∣ ru y - ru x)
   (hru_fl : ∀ y : TenIdx, ru (flip y) + ru y = u₀ * (2 * ↑(4 * N) * (2 * (y.1.val : ℤ))))
   (hbu_fl : ∀ y : TenIdx, bu (flip y) + bu y = v₀ * (2 * ↑(4 * N) * (2 * (y.1.val : ℤ))))
   (hFU_τ : ∀ r₀, ∀ x ∈ univ.filter (fun y => (5 : ℤ) ^ a ∣ ru y - r₀) \ R,
     τ x ∈ univ.filter (fun y => (5 : ℤ) ^ a ∣ ru y - r₀) \ R)
   (bJ : ∀ r₀, (∑ y ∈ R with (5 : ℤ) ^ a ∣ ru y - r₀, root M (bu y)) ≠ 0 →
     (∀ t ∈ range 5, 1 ≤ (R.filter (fun y =>
       (5 : ℤ) ^ a ∣ ru y - (r₀ + (t : ℤ) * (5 : ℤ) ^ (a - 1)))).card) ∧
     5 ≤ (R.filter (fun y => (5 : ℤ) ^ (a - 1) ∣ ru y - r₀)).card)
   {x : TenIdx} (hxR : x ∈ R) : (5 : ℤ) ^ (a - 1) ∣ ru x := by
 rcases le_or_gt a 1 with ha1|ha2
 · rw [Nat.sub_eq_zero_of_le ha1, pow_zero]; exact one_dvd _
 by_contra hnd
 set B : ℤ := (5 : ℤ) ^ (a - 1)
 have hA : (5 : ℤ) ^ a = B * 5 := by dsimp [B]; rw [← pow_succ]; congr 1; omega
 have h4N : (4 * N : ℤ) = B * M := by
   have hf : (20 : ℤ) * N = (5 : ℤ) ^ a * M := by exact_mod_cast bB
   rw [hA] at hf; linarith
 have hflB : ∀ y, B ∣ ru (flip y) + ru y := fun y =>
   ⟨u₀ * (2 * M * (2 * y.1.val)), by rw [hru_fl]; push_cast; rw [h4N]; ring1⟩
 let FU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun y => (5 : ℤ) ^ a ∣ ru y - r₀)
 let CU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun y => B ∣ ru y - r₀)
 let fib : ℤ → ℂ := fun r₀ => ∑ y ∈ R with (5 : ℤ) ^ a ∣ ru y - r₀, root M (bu y)
 have BG : (CU (ru x)).image flip = CU (-ru x) := g6 hflB (ru x)
 have bK : Disjoint (CU (ru x)) ((CU (ru x)).image flip) := by
   rw [BG]; refine disjoint_left.mpr fun y h₁ h₂ => hnd ?_
   exact (Coprime.isCoprime ((by norm_num : Coprime 5 2).pow_left (a - 1))).dvd_of_dvd_mul_left
     (by have := dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2; rwa [show ru y - -ru x -
          (ru y - ru x) = 2 * ru x by ring1] at this)
 obtain ⟨hCU_inj, bP⟩ := BE (CU (ru x)) bK
 have bP' : (CU (-ru x)).card ≤ 5 := by rw [← BG, cZ]; exact bP
 have hFR : ∀ r₀, R.filter (fun y => (5 : ℤ) ^ a ∣ ru y - r₀) = FU r₀ ∩ R := fun r₀ => by
   ext y; simp [FU, and_comm]
 by_cases hf0 : fib (ru x) ≠ 0
 · have bO : ∀ r₀, (∑ y ∈ CU r₀ ∩ R, pentTerm z y) = 0 := fun r₀ => by
     rw [show CU r₀ ∩ R = R.filter (fun y => (5 ^ (a - 1) : ℤ) ∣ ru y - r₀) by
       ext y; simp [CU, B, and_comm],
       sum_congr rfl fun y _ => heu y]
     exact cs0 R prime_five (by omega) hM hcop ru bu hsum' r₀
   have hCU_τ : ∀ r₀, ∀ y ∈ CU r₀ \ R, τ y ∈ CU r₀ \ R := fun r₀ y hy => by
     obtain ⟨hyC, hyR⟩ := mem_sdiff.mp hy
     obtain ⟨htD, _, _, hts⟩ := hτ y (mem_sdiff.mpr ⟨mem_univ _, hyR⟩)
     have hdv : (5 : ℤ) ^ (a - 1) ∣ ru (τ y) - r₀ := by
       have h1 := dvd_trans (pow_dvd_pow 5 (sub_le a 1)) (aA y (τ y) hts)
       simpa using dvd_add h1 (mem_filter.mp hyC).2
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdv⟩, (mem_sdiff.mp htD).2⟩
   exact aS (CU (ru x)) bK (hCU_τ _) (by rw [BG]; exact hCU_τ _)
     ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, hxR⟩⟩
     (bO _) (by rw [BG]; exact bO _)
 · have hf0' : fib (ru x) = 0 := not_not.mp hf0
   set FR := FU (ru x) ∩ R; have cF : FR ⊆ CU (ru x) := fun y hy => mem_filter.mpr ⟨mem_univ _,
     dvd_trans (pow_dvd_pow 5 (sub_le a 1)) (mem_filter.mp (mem_inter.mp hy).1).2⟩
   have jT : PFr (fun y => root M (bu y)) FR := fun y₁ h₁ y₂ h₂ h12 =>
     hpf y₁ (mem_inter.mp h₁).2 y₂ (mem_inter.mp h₂).2 (by
       have he : ∀ y ∈ FR, pentTerm z y = root (5 ^ a) (ru x) * root M (bu y) := fun y hy => by
         rw [heu y]; congr 1; exact (rt_e (pow_pos (by norm_num) a) _ _).mpr
           (by exact_mod_cast (mem_filter.mp (mem_inter.mp hy).1).2)
       rw [he y₁ h₁, he y₂ h₂, ← mul_add, h12, mul_zero])
   have dY : (∑ y ∈ FR, root M (bu y)) = 0 := by dsimp [FR]; rw [← hFR]; exact hf0'
   have := h8 (fun y _ => r_nm M (bu y)) jT dY
   have : 0 < FR.card ∧ FR.card ≤ 5 := ⟨card_pos.mpr ⟨x, mem_inter.mpr
       ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, hxR⟩⟩,
      (card_le_card cF).trans bP⟩
   rcases (by omega : FR.card = 3 ∨ FR.card = 5) with hc3|hc5
   · obtain ⟨w, f, hw, hfinj, BH, hfu⟩ := hX (fun y _ => r_nm M (bu y)) hc3 dY
     have eP : ∀ k, flip (f k) ∈ CU (-ru x) := fun k => by
       rw [← BG]; exact mem_image_of_mem flip (cF (BH k))
     let G : Fin 3 → Finset TenIdx := fun k => FU (ru (flip (f k)))
     have hGdj : Set.PairwiseDisjoint (↑(univ : Finset (Fin 3))) G :=
       fun k₁ _ k₂ _ hne => disjoint_left.mpr fun y h₁ h₂ => hne <| hfinj <|
         hCU_inj _ (cF (BH k₁)) _ (cF (BH k₂)) <| by
           have hd : (5 : ℤ) ^ a ∣ (u₀ * M) * (4 * (((f k₁).1.val : ℤ) - (f k₂).1.val) * B) := by
             have hc : (u₀ * M) * (4 * (((f k₁).1.val : ℤ) - (f k₂).1.val) * B) =
                 (ru y - ru (flip (f k₂))) - (ru y - ru (flip (f k₁))) +
                 ((ru (f k₁) - ru x) - (ru (f k₂) - ru x)) := by
               have s1 := hru_fl (f k₁); have s2 := hru_fl (f k₂)
               push_cast at s1 s2; rw [h4N] at s1 s2; linarith
             rw [hc]; exact dvd_add (dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2)
               (dvd_sub (mem_filter.mp (mem_inter.mp (BH k₁)).1).2
                 (mem_filter.mp (mem_inter.mp (BH k₂)).1).2)
           have huc : IsCoprime ((5 : ℤ) ^ a) (u₀ * M) := ⟨v₀, 1, by linarith⟩
           rcases huc.dvd_of_dvd_mul_left hd with ⟨q, hq⟩
           rw [hA] at hq
           have := mul_right_cancel₀ (pow_ne_zero (a - 1) (by norm_num : (5 : ℤ) ≠ 0))
             (show 4 * (((f k₁).1.val : ℤ) - (f k₂).1.val) * B = 5 * q * B by linarith)
           have := (f k₁).1.isLt; have := (f k₂).1.isLt; exact Fin.ext (by omega)
     have fM : ∀ k, flip (f k) ∈ G k := fun k => mem_filter.mpr ⟨mem_univ _, by simp⟩
     have hGsum : (G 0).card + (G 1).card + (G 2).card ≤ 5 := by
       rw [← Fin.sum_univ_three (fun k => (G k).card), ← card_biUnion hGdj]
       refine (card_le_card (biUnion_subset.mpr fun k _ y hy => ?_)).trans bP'
       exact mem_filter.mpr ⟨mem_univ _,
         (by have :=
              dvd_add (dvd_trans (pow_dvd_pow 5 (sub_le a 1)) (mem_filter.mp hy).2) (mem_filter.mp
         (eP k)).2; rwa [show ru y - ru (flip (f k)) + (ru (flip (f k)) - -ru x) = ru y -
         -ru x by ring1] at this)⟩
     have := card_pos.mpr ⟨_, fM 0⟩; have := card_pos.mpr ⟨_, fM 1⟩; have := card_pos.mpr ⟨_, fM 2⟩
     obtain ⟨k0, hk₀⟩ : ∃ k0 : Fin 3, (G k0).card = 1 := by
       rcases (by omega : (G 0).card = 1 ∨ (G 1).card = 1 ∨ (G 2).card = 1) with h|h|h
       · exact ⟨0, h⟩
       · exact ⟨1, h⟩
       · exact ⟨2, h⟩
     have eD : ∀ k, (G k).card = 1 → G k = {flip (f k)} := fun k hk => by
       obtain ⟨y, hy⟩ := card_eq_one.mp hk
       have hm := fM k; rw [hy, mem_singleton] at hm; rw [hy, hm]
     have eQ : ∀ k, G k = {flip (f k)} → fib (-ru x) = root M (bu (flip (f k))) := fun k hk => by
         have hkR := m5 hτ_ev (hFU_τ _) hk; rcases (mem_filter.mp (eP k)).2 with ⟨t, ht⟩
         dsimp only [fib]
         rw [← hsl (-ru x) t,
           show -ru x + t * (5 : ℤ) ^ (a - 1) =
           ru (flip (f k)) by dsimp [B] at ht; linarith]; rw [hFR,
           show FU (ru (flip (f k))) = G k from rfl, hk, inter_eq_left.mpr
           (by simp [hkR]), sum_singleton]
     have hfn : fib (-ru x) ≠ 0 := by rw [eQ k0 (eD k0 hk₀)]; exact r_n0 _ _
     have hall5 := (bJ (-ru x) hfn).1
     have hdj5 := e6 (by norm_num : 0 < 5) (by omega : 1 ≤ a) ru (-ru x)
     have hG1 : ∀ k, G k = {flip (f k)} := fun k => eD k <| by
       rcases (mem_filter.mp (eP k)).2 with ⟨tk, htk⟩
       set t0 := (tk % 5).toNat
       have ht₀c : (t0 : ℤ) = tk % 5 := toNat_of_nonneg (emod_nonneg _ (by norm_num))
       have ht₀lt : t0 < 5 := by have := emod_lt_of_pos tk (by norm_num : (0 : ℤ) < 5); omega
       have hGe : G k = FU (-ru x + (t0 : ℤ) * B) := by
         have hd : (5 : ℤ) ^ a ∣ ru (flip (f k)) - (-ru x + (t0 : ℤ) * B) :=
           ⟨tk / 5, by rw [hA, ht₀c]; linear_combination htk - B * emod_add_mul_ediv tk 5⟩
         ext y; simp only [G, FU, mem_filter, mem_univ, true_and]
         exact ⟨fun h => by simpa using dvd_add h hd, fun h => by simpa using dvd_sub h hd⟩
       have fO : ∑ t ∈ range 5, (FU (-ru x + (t : ℤ) * B)).card ≤ 5 := by
         change ∑ t ∈ range 5,
           (univ.filter (fun y => (5 : ℤ) ^ a ∣ ru y - (-ru x + t * (5 : ℤ) ^ (a - 1)))).card ≤ 5
         rw [← card_biUnion (by simpa only [cast_ofNat] using hdj5)]
         refine (card_le_card (biUnion_subset.mpr fun t _ y hy => ?_)).trans bP'
         rcases (mem_filter.mp hy).2 with ⟨q, hq⟩
         exact mem_filter.mpr ⟨mem_univ _, ⟨t + 5 * q, by rw [hA] at hq; linarith⟩⟩
       have hp5 : ∀ t ∈ range 5, 1 ≤ (FU (-ru x + (t : ℤ) * B)).card := fun t ht =>
         (hall5 t ht).trans (card_le_card fun y hy =>
           mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
       have hm0 : t0 ∈ range 5 := mem_range.mpr ht₀lt; rw [← add_sum_erase _ _ hm0] at fO
       have h4 : 4 ≤ ∑ t ∈ (range 5).erase t0, (FU (-ru x + (t : ℤ) * B)).card := by
         calc 4 = ∑ _t ∈ (range 5).erase t0, 1 := by simp [card_erase_of_mem hm0]
           _ ≤ _ := sum_le_sum fun t ht => hp5 t (mem_of_mem_erase ht)
       have := hp5 t0 hm0; change (G k).card = 1; rw [hGe]; omega
     have aI : ∀ y, root M (bu (flip y)) = (root M (bu y))⁻¹ := fun y => by
       rw [← r_ng, rt_e hM, sub_neg_eq_add, hbu_fl y]
       exact ⟨v₀ * (2 * B * (2 * y.1.val)), by push_cast; rw [h4N]; ring1⟩
     have nV : root M (bu (f 0)) = root M (bu (f 1)) := inv_injective <| by
       rw [← aI, ← aI, ← eQ 0 (hG1 0), ← eQ 1 (hG1 1)]
     rw [hfu 0, hfu 1] at nV; simp [r_0] at nV; have hw0 : w ≠ 0 := fun h => by simp [h] at hw
     rcases (rt1 (by norm_num : 0 < 3) 1).mp (mul_left_cancel₀ hw0
       (by simpa using nV.symm)) with ⟨q, hq⟩; omega
   · obtain ⟨w, f, _, _, hfu⟩ := hY hM
       (fun y _ => r_ps hM.ne' (bu y)) jT hc5 dY
     have h0 := hfu 0; have h1 := hfu 1
     simp only [val_zero, val_one, cast_eq_zero, cast_one, r_0, mul_one] at h0 h1; rw [← h0] at h1
     have hr5 : (root 5 1) ^ M = 1 := by
       rw [show root 5 1 = root M (bu (f 1) - bu (f 0)) by
         rw [r_sb, h1, mul_div_cancel_left₀ _ (r_n0 _ _)], r_ps hM.ne']
     rw [r_pw, one_mul, rt1 (by norm_num)] at hr5; rcases hr5 with ⟨q, hq⟩
     exact prime_five.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ⟨q.toNat, by omega⟩)
private lemma reduced_pow_sixty {z : Fin 5 → ℂ} {N : ℕ} (hN : 0 < N)
   (hzpow : ∀ j : Fin 5, (z j) ^ N = 1) (hnot55 : ¬ IsFivePlusFive z)
   {R : Finset TenIdx} {τ : TenIdx → TenIdx}
   (hpf : PFr (pentTerm z) R) (hsumR : ∑ x ∈ R, pentTerm z x = 0)
   (hτ : ∀ x ∈ (univ : Finset TenIdx) \ R,
     τ x ∈ (univ : Finset TenIdx) \ R ∧ τ x ≠ x ∧ τ (τ x) = x ∧
     pentTerm z (τ x) + pentTerm z x = 0)
   (hRne : R.Nonempty) : ∀ j : Fin 5, (z j) ^ 60 = 1 := by
 have hz0 : ∀ j, z j ≠ 0 := fun j h => zero_ne_one
   (by have := hzpow j; rwa [h, zero_pow hN.ne'] at this)
 have hK : 0 < 20 * N := by positivity
 have d7 : ∀ x : TenIdx, (pentTerm z x) ^ (20 * N) = 1 := fun ⟨j, b⟩ => by
   have hzK : (z j) ^ (20 * N) = 1 := by rw [mul_comm, pow_mul, hzpow j, one_pow]
   have h5K : (root 5 (2 * (j.val : ℤ))) ^ (20 * N) = 1 := by
     rw [show 20 * N = 5 * (4 * N) by ring1, pow_mul, r_ps (by norm_num), one_pow]
   cases b <;> simp [pentTerm, mul_pow, hzK, h5K]
 have BA : ∀ x : TenIdx, ‖pentTerm z x‖ = 1 := fun x => by
   obtain ⟨k, _, hk⟩ := f8 hK (d7 x); rw [hk, r_nm]
 have hτ_sum : ∀ D ⊆ univ \ R, (∀ x ∈ D, τ x ∈ D) → (∑ x ∈ D, pentTerm z x) = 0 :=
   fun D hD aI => by
     have h1 : (∑ x ∈ D, pentTerm z (τ x)) = ∑ x ∈ D, pentTerm z x :=
       Finset.sum_bij (fun x _ => τ x) aI
         (fun x hx y hy h => by rw [← (hτ x (hD hx)).2.2.1, h, (hτ y (hD hy)).2.2.1])
         (fun y hy => ⟨τ y, aI y hy, (hτ y (hD hy)).2.2.1⟩) (fun _ _ => rfl)
     have h2 : (∑ x ∈ D, (pentTerm z (τ x) + pentTerm z x)) = 0 :=
       sum_eq_zero fun x hx => (hτ x (hD hx)).2.2.2
     rw [sum_add_distrib, h1] at h2; linear_combination h2 / 2
 have hτ_ev : ∀ D ⊆ univ \ R, (∀ x ∈ D, τ x ∈ D) → D.card % 2 = 0 := by
   intro D; induction hn : D.card using Nat.strong_induction_on generalizing D with
   | h k ih =>
     intro hD aI; rcases D.eq_empty_or_nonempty with rfl|⟨x, hx⟩
     · simp at hn; omega
     · obtain ⟨_, hne, hxx, _⟩ := hτ x (hD hx)
       let D' := (D.erase x).erase (τ x)
       have aB : D' ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
       have hc : D.card = D'.card + 2 := by
         have heq : D'.card = ((D.erase x).erase (τ x)).card := rfl
         rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hne, aI x hx⟩), card_erase_of_mem hx]
         have := one_lt_card.mpr ⟨τ x, aI x hx, x, hx, hne⟩; omega
       have := ih D'.card (by omega) D' rfl (aB.trans hD) fun y hy => by
         obtain ⟨h1, hy'⟩ := mem_erase.mp hy; obtain ⟨h2, hyD⟩ := mem_erase.mp hy'
         have hyy := (hτ y (hD hyD)).2.2.1
         exact mem_erase.mpr ⟨fun h => h2 (by rw [← hyy, h, hxx]),
           mem_erase.mpr ⟨fun h => h1 (by rw [← hyy, h]), aI y hyD⟩⟩
       omega
 have BE : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧ S.card ≤ 5 := fun S hd => by
   have bD : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y := fun ⟨j1, b₁⟩ h₁ ⟨j2, b₂⟩ h₂ hj => by
     dsimp at hj; subst hj; cases b₁ <;> cases b₂ <;> first | rfl |
       exact (disjoint_left.mp hd h₂ (mem_image_of_mem flip h₁)).elim
   refine ⟨bD, ?_⟩
   rw [← card_image_of_injOn (fun x hx y hy h => bD x hx y hy h)]
   exact (card_le_card (subset_univ _)).trans (by simp)
 have gW : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S \ R, τ x ∈ S \ R) → (S ∩ R).card = 3 → (∑ x ∈ S ∩ R, pentTerm z x) = 0 →
     (∑ x ∈ S.image flip, pentTerm z x) = 0 → False := fun S hdj hτ1 hc3 hs1 hsU2 => by
   obtain ⟨bD, hle5⟩ := BE S hdj
   obtain ⟨w, f, hw, hfinj, BH, hfu⟩ := hX (fun a _ => BA a) hc3 hs1
   have hno := hG hz0 BA hw f
     (fun a b h => hfinj (bD _ (mem_inter.mp (BH a)).1
       _ (mem_inter.mp (BH b)).1 h)) hfu
   have hSR : S ∩ R = univ.image f := (eq_of_subset_of_card_le
     (fun _ hz => by rcases mem_image.mp hz with ⟨k, _, rfl⟩; exact BH k)
     (by rw [card_image_of_injective _ hfinj, hc3]; simp)).symm
   have hcd := card_inter_add_card_sdiff S R
   have hev := hτ_ev (S \ R) (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩) hτ1
   rw [sum_image (fun a _ b _ h => fl_b.1 h), ← sum_inter_add_sum_sdiff S R, hSR,
     sum_image (fun a _ b _ h => hfinj h)] at hsU2
   rcases (by omega : (S \ R).card = 0 ∨ (S \ R).card = 2) with h0|h2
   · rw [card_eq_zero.mp h0, sum_empty, add_zero] at hsU2; exact hno.1 hsU2
   · obtain ⟨q₁, q₂, hqne, hqeq⟩ := card_eq_two.mp h2
     have hq₁ : q₁ ∈ S \ R := by simp [hqeq]
     have hq₂ : q₂ ∈ S \ R := by simp [hqeq]
     have hd₁ := hτ q₁ (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hq₁).2⟩)
     have htq : τ q₁ = q₂ := by
       have ht := hτ1 q₁ hq₁; rw [hqeq] at ht; simpa [hd₁.2.1] using ht
     have kW : ∀ k (q : TenIdx), q ∈ S \ R → (f k).1 ≠ q.1 := fun k q hq h =>
       (mem_sdiff.mp hq).2 (bD _ (mem_inter.mp (BH k)).1
         _ (mem_sdiff.mp hq).1 h ▸ (mem_inter.mp (BH k)).2)
     rw [hqeq, sum_pair hqne, ← add_assoc] at hsU2
     exact hno.2 q₁ q₂ (fun h => hqne (bD _ (mem_sdiff.mp hq₁).1
         _ (mem_sdiff.mp hq₂).1 h))
       (by rw [← htq, add_comm]; exact hd₁.2.2.2) (fun k => ⟨kW k q₁ hq₁, kW k q₂ hq₂⟩)
       ⟨20 * N, hK,
         by rw [show w = pentTerm z (f 0) by simpa [r_0] using (hfu 0).symm]; exact d7 (f 0),
         d7 q₁⟩ hsU2
 have aS : ∀ S : Finset TenIdx, Disjoint S (S.image flip) →
     (∀ x ∈ S \ R, τ x ∈ S \ R) → (∀ x ∈ S.image flip \ R, τ x ∈ S.image flip \ R) →
     (S ∩ R).Nonempty → (∑ x ∈ S ∩ R, pentTerm z x) = 0 →
     (∑ x ∈ S.image flip ∩ R, pentTerm z x) = 0 → False :=
   fun S hdj hτ1 hτ2 hne1 hs1 hs2 => by
     have hsU : ∀ T : Finset TenIdx, (∑ x ∈ T ∩ R, pentTerm z x) = 0 →
         (∀ x ∈ T \ R, τ x ∈ T \ R) → (∑ x ∈ T, pentTerm z x) = 0 := fun T hs hT => by
       rw [← sum_inter_add_sum_sdiff T R, hs, zero_add]
       exact hτ_sum _ (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩) hT
     have hc35 : ∀ T : Finset TenIdx, T.card ≤ 5 → (∑ x ∈ T ∩ R, pentTerm z x) = 0 →
         (∀ x ∈ T \ R, τ x ∈ T \ R) → (T ∩ R).card = 0 ∨ (T ∩ R).card = 3 ∨ (T ∩ R).card = 5 :=
       fun T hle hs hT => by
         have := h8 (fun a _ => BA a)
           (fun a ha b hb => hpf a (mem_inter.mp ha).2 b (mem_inter.mp hb).2) hs
         have := card_le_card (inter_subset_left (s₁ := T) (s₂ := R)); omega
     have nO := (BE S hdj).2; have := card_pos.mpr hne1
     rcases hc35 S nO hs1 hτ1 with h0|hc3|hc5
     · omega
     · exact gW S hdj hτ1 hc3 hs1 (hsU _ hs2 hτ2)
     · have hS1 : S ∩ R = S := eq_of_subset_of_card_le inter_subset_left (by omega)
       have hc1 : S.card = 5 := by rw [← hS1, hc5]
       set S2 := S.image flip; have hc2 : S2.card = 5 := by
         rw [card_image_of_injective _ (Involutive.injective fl_i), hc1]
       have hfl2 : S2.image flip = S := by
         ext x; simp only [S2, mem_image]
         exact ⟨fun ⟨_, ⟨w, hw, h1⟩, h2⟩ => by rwa [← h2, ← h1, fl_i],
           fun hx => ⟨flip x, ⟨x, hx, rfl⟩, fl_i x⟩⟩
       rcases hc35 S2 (by omega) hs2 hτ2 with h20|h23|h25
       · have := hτ_ev (S2 \ R) (fun x hx => mem_sdiff.mpr
           ⟨mem_univ _, (mem_sdiff.mp hx).2⟩) hτ2
         have := card_inter_add_card_sdiff S2 R; omega
       · exact gW S2 (by rw [hfl2]; exact hdj.symm) hτ2 h23 hs2
           (by rw [hfl2]; exact hsU S hs1 hτ1)
       · have hS2 : S2 ∩ R = S2 := eq_of_subset_of_card_le inter_subset_left (by omega)
         exact hnot55 (f9 hK d7 hdj hc1 hc2
           (fun a ha b hb => hpf a (mem_inter.mp (hS1 ▸ ha)).2
             b (mem_inter.mp (hS1 ▸ hb)).2)
           (fun a ha b hb => hpf a (mem_inter.mp (hS2 ▸ ha)).2
             b (mem_inter.mp (hS2 ▸ hb)).2)
           (by rwa [← hS1]) (by rwa [← hS2]))
 have nD : ∀ p a M : ℕ, p.Prime → 1 ≤ a → 0 < M → Coprime p M → 20 * N = p ^ a * M →
     ∀ x ∈ R, (pentTerm z x) ^ (Nat.gcd (p ^ a) 60 * M) = 1 := by
   intro p a M hp ha1 hM hcop bB
   have BC : 0 < p ^ a := pow_pos hp.pos a
   obtain ⟨u₀, v₀, huv0, hsp⟩ := e5 BC hM (hcop.pow_left a)
   have hzK : ∀ j, (z j) ^ (20 * N) = 1 := fun j => by rw [mul_comm, pow_mul, hzpow j, one_pow]
   let kz : Fin 5 → ℤ := fun j => ↑(Classical.choose (f8 hK (hzK j)))
   let eu : TenIdx → ℤ := fun x =>
     (4 * N : ℕ) * (2 * (x.1.val : ℤ)) + if x.2 then kz x.1 else -kz x.1
   let ru : TenIdx → ℤ := fun x => u₀ * eu x
   let bu : TenIdx → ℤ := fun x => v₀ * eu x
   have heu : ∀ x, pentTerm z x = root (p ^ a) (ru x) * root M (bu x) := fun ⟨j, b⟩ => by
     have hkz : z j = root (p ^ a * M) (kz j) := bB ▸ (Classical.choose_spec (f8 hK (hzK j))).2
     have hxi : root 5 (2 * (j.val : ℤ)) = root (p ^ a * M) ((4 * N : ℕ) * (2 * (j.val : ℤ))) := by
       rw [← bB, show 20 * N = (4 * N) * 5 by ring1]
       exact (rml (by omega : 4 * N ≠ 0) 5 _).symm
     cases b <;> simpa only [pentTerm, ru, bu, eu, false_eq_true, ↓reduceIte,
       hxi, hkz, ← r_ng, ← r_ad] using hsp _
   have hsum' : ∑ x ∈ R, root (p ^ a) (ru x) * root M (bu x) = 0 :=
     (sum_congr rfl fun x _ => (heu x).symm).trans hsumR
   have hsl : ∀ r₀ k : ℤ, (∑ i ∈ R with (p : ℤ) ^ a ∣ ru i - (r₀ + k * (p : ℤ) ^ (a - 1)),
       root M (bu i)) = ∑ i ∈ R with (p : ℤ) ^ a ∣ ru i - r₀, root M (bu i) :=
     j5 R hp ha1 hM hcop ru bu hsum'
   have eF : p ≠ 2 → ∀ x y, pentTerm z y + pentTerm z x = 0 → (p : ℤ) ^ a ∣ ru y - ru x :=
     fun hp2 x y hxy => by
       have h2M : 2 ∣ M := ((prime_two.coprime_iff_not_dvd.mpr fun h =>
         hp2 ((hp.dvd_iff_eq (by norm_num)).mp h)).pow_right a).dvd_of_dvd_mul_left
           (bB ▸ ⟨10 * N, by ring1⟩)
       rcases h2M with ⟨m, rfl⟩
       have heq : root (p ^ a) (ru y) * root (2 * m) (bu y) =
           root (p ^ a) (ru x) * root (2 * m) (bu x + m) := by
         rw [r_ah (by omega), mul_neg, ← heu y, ← heu x]; linear_combination hxy
       have hm := congr_arg (· ^ (2 * m)) heq
       simp only [mul_pow, r_ps (by omega : 2 * m ≠ 0), mul_one, r_pw, rt_e BC] at hm
       exact (Coprime.isCoprime (hcop.pow_left a)).dvd_of_dvd_mul_right
         (by push_cast at hm ⊢; rwa [sub_mul])
   have aV : p ≠ 5 → ∀ x, (p : ℤ) ^ a ∣ ru (flip x) + ru x := fun hp5 ⟨j, b⟩ => by
     rcases ((hp.coprime_iff_not_dvd.mpr fun h =>
       hp5 ((prime_five.dvd_iff_eq hp.ne_one).mp h).symm).pow_left a).dvd_of_dvd_mul_right
         (show p ^ a ∣ 4 * N * 5 by rw [show 4 * N * 5 = 20 * N by ring1,
                                                                    bB]; exact dvd_mul_right _ _)
       with ⟨q, hq⟩
     refine ⟨u₀ * 2 * q * (2 * j.val), ?_⟩
     have hs : eu (flip (j, b)) + eu (j, b) = 2 * (4 * N : ℕ) * (2 * (j.val : ℤ)) := by
       cases b <;> simp [eu, flip] <;> ring1
     dsimp [ru]; rw [← mul_add, hs, hq]; push_cast; ring1
   have dP : ∀ e x, p ^ e ∣ 60 → (p : ℤ) ^ (a - e) ∣ ru x →
       (pentTerm z x) ^ (Nat.gcd (p ^ a) 60 * M) = 1 := fun e x he ⟨g₂, hg2⟩ => by
     rcases Nat.dvd_gcd (pow_dvd_pow p (Nat.min_le_left a e))
       (dvd_trans (pow_dvd_pow p (Nat.min_le_right a e)) he) with ⟨g₁, hg₁⟩
     rw [heu x, mul_pow, r_pw, r_pw, (rt1 BC _).mpr ⟨g₂ * g₁ * M, by
         push_cast [hg₁]; rw [hg2, show (p : ℤ) ^ a = (p : ℤ) ^ (a - e) * (p : ℤ) ^ min a e by
           rw [← pow_add, show a - e + min a e = a by omega]]; ring1⟩,
       (rt1 hM _).mpr ⟨bu x * (p ^ a).gcd 60, by push_cast; ring1⟩, one_mul]
   let FU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun x => (p : ℤ) ^ a ∣ ru x - r₀)
   have hFU_τ : p ≠ 2 → ∀ r₀, ∀ x ∈ FU r₀ \ R, τ x ∈ FU r₀ \ R := fun hp2 r₀ x hx => by
     obtain ⟨hxF, hxR⟩ := mem_sdiff.mp hx
     obtain ⟨htD, _, _, hts⟩ := hτ x (mem_sdiff.mpr ⟨mem_univ _, hxR⟩)
     exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
       by simpa using dvd_add (eF hp2 x (τ x) hts) (mem_filter.mp hxF).2⟩, (mem_sdiff.mp htD).2⟩
   have aL : ∀ r₀, (∑ x ∈ R with (p : ℤ) ^ a ∣ ru x - r₀, root M (bu x)) = 0 →
       (∑ x ∈ FU r₀ ∩ R, pentTerm z x) = 0 := fun r₀ h0 => by
     rw [show FU r₀ ∩ R = R.filter (fun x => (p : ℤ) ^ a ∣ ru x - r₀) by ext x; simp [FU,
         and_comm],
       sum_congr rfl fun x hx => show pentTerm z x = root (p ^ a) r₀ * root M (bu x) by
         rw [heu x]; congr 1; exact (rt_e BC _ _).mpr
           (by exact_mod_cast (mem_filter.mp hx).2), ← mul_sum, h0, mul_zero]
   have bJ : ∀ r₀, (∑ x ∈ R with (p : ℤ) ^ a ∣ ru x - r₀, root M (bu x)) ≠ 0 →
       (∀ t ∈ range p, 1 ≤ (R.filter (fun x =>
         (p : ℤ) ^ a ∣ ru x - (r₀ + (t : ℤ) * (p : ℤ) ^ (a - 1)))).card) ∧
       p ≤ (R.filter (fun x => (p : ℤ) ^ (a - 1) ∣ ru x - r₀)).card := fun r₀ hne => by
     have aG : ∀ t ∈ range p, 1 ≤ (R.filter (fun x =>
         (p : ℤ) ^ a ∣ ru x - (r₀ + (t : ℤ) * (p : ℤ) ^ (a - 1)))).card := fun t _ =>
       card_pos.mpr (nonempty_of_ne_empty fun he =>
         hne ((hsl r₀ t).symm.trans (by rw [he, sum_empty])))
     refine ⟨aG, ?_⟩
     have hdj := e6 hp.pos ha1 ru r₀
     calc p = ∑ _t ∈ range p, 1 := by simp
       _ ≤ ∑ t ∈ range p, _ := sum_le_sum aG
       _ = ((range p).biUnion _).card := (card_biUnion fun t₁ h₁ t₂ h₂ h =>
           (hdj h₁ h₂ h).mono (fun y hy => mem_filter.mpr ⟨mem_univ _,
             (mem_filter.mp hy).2⟩) (fun y hy => mem_filter.mpr
               ⟨mem_univ _, (mem_filter.mp hy).2⟩)).symm
       _ ≤ _ := card_le_card (biUnion_subset.mpr fun t _ y hy => by
           obtain ⟨hyR, q, hq⟩ := mem_filter.mp hy
           rw [show (p : ℤ) ^ a = (p : ℤ) ^ (a - 1) * p by rw [← pow_succ]; congr 1; omega] at hq
           exact mem_filter.mpr ⟨hyR, t + p * q, by linarith⟩)
   by_cases hp2 : p = 2
   · subst hp2; intro x hxR; refine dP 2 x (by norm_num) ?_
     rcases le_or_gt a 2 with ha2|ha3
     · rw [Nat.sub_eq_zero_of_le ha2, pow_zero]; exact one_dvd _
     by_contra hnd
     set B : ℤ := (2 : ℤ) ^ (a - 1)
     let CU : ℤ → Finset TenIdx := fun r₀ => univ.filter (fun y => B ∣ ru y - r₀)
     have BG : ∀ r₀, (CU r₀).image flip = CU (-r₀) := g6 (fun w =>
       dvd_trans (pow_dvd_pow 2 (sub_le a 1)) (aV (by norm_num) w))
     have bK : Disjoint (CU (ru x)) ((CU (ru x)).image flip) := by
       rw [BG]; refine disjoint_left.mpr fun y h₁ h₂ => hnd ?_
       rcases dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2 with ⟨q, hq⟩
       rw [show B = 2 * (2 : ℤ) ^ (a - 2) by dsimp [B]; rw [← pow_succ']; congr 1; omega] at hq
       exact ⟨q, by push_cast at hq ⊢; linarith⟩
     have hCU_τ : ∀ r₀, ∀ y ∈ CU r₀ \ R, τ y ∈ CU r₀ \ R := fun r₀ y hy => by
       obtain ⟨hyC, hyR⟩ := mem_sdiff.mp hy
       obtain ⟨htD, _, _, hts⟩ := hτ y (mem_sdiff.mpr ⟨mem_univ _, hyR⟩)
       have nI : root (2 ^ a) (ru (τ y)) * root M (bu (τ y)) =
           root (2 ^ a) (ru y + B) * root M (bu y) := by
         have hrB : root (2 ^ a) (ru y + B) = -root (2 ^ a) (ru y) := by
           rw [show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ']; congr 1; omega,
             show B = (2 ^ (a - 1) : ℕ) by simp [B], r_ah (pow_pos (by norm_num) _)]
         rw [hrB, neg_mul, ← heu (τ y), ← heu y]; linear_combination hts
       have hm := congr_arg (· ^ M) nI
       simp only [mul_pow, r_ps hM.ne', mul_one, r_pw, rt_e BC] at hm
       rcases (Coprime.isCoprime (hcop.pow_left a)).dvd_of_dvd_mul_right
         (show (2 : ℤ) ^ a ∣ (ru (τ y) - (ru y + B)) * M by
           push_cast at hm ⊢; rwa [sub_mul]) with ⟨q, hq⟩
       have h2B : (2 : ℤ) ^ a = 2 * B := by dsimp [B]; rw [← pow_succ']; congr 1; omega
       simp only [cast_pow, cast_ofNat, h2B] at hq; rcases (mem_filter.mp hyC).2 with ⟨q₀, hq₀⟩
       exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
         ⟨2 * q + 1 + q₀, by linarith⟩⟩, (mem_sdiff.mp htD).2⟩
     have bO : ∀ r₀, (∑ y ∈ CU r₀ ∩ R, pentTerm z y) = 0 := fun r₀ => by
       rw [show CU r₀ ∩ R = R.filter (fun y => (2 ^ (a - 1) : ℤ) ∣ ru y - r₀) by
         ext y; simp [CU, B, and_comm], sum_congr rfl fun y _ => heu y]
       exact cs0 R prime_two ha1 hM hcop ru bu hsum' r₀
     exact aS (CU (ru x)) bK (hCU_τ _) (by rw [BG]; exact hCU_τ _)
       ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, hxR⟩⟩
       (bO _) (by rw [BG]; exact bO _)
   · by_cases hp3 : p = 3
     · subst hp3; exact fun x hx => dP 1 x (by norm_num) (reduced_kill_p3 hz0 hτ_ev BE
         aS hM hcop heu hsl (aV (by norm_num)) (hFU_τ (by norm_num)) aL hx)
     · by_cases hp5 : p = 5
       · subst hp5; exact fun x hx => dP 1 x (by norm_num) (reduced_kill_p5 hpf hτ hτ_ev
           BE aS hM hcop bB huv0 heu hsum' hsl (eF (by norm_num))
           (fun ⟨j, b⟩ => by cases b <;> simp [ru, eu, flip] <;> ring1)
           (fun ⟨j, b⟩ => by cases b <;> simp [bu, eu, flip] <;> ring1)
           (hFU_τ (by norm_num)) bJ hx)
       · intro x hxR; refine dP 0 x (by norm_num) ?_; rw [Nat.sub_zero]; by_contra hnd
         have aN : ∀ r₀, (FU r₀).image flip = FU (-r₀) := g6 (aV hp5)
         have kZ : ∀ r₀, ¬ (p : ℤ) ^ a ∣ r₀ →
             (∑ y ∈ R with (p : ℤ) ^ a ∣ ru y - r₀, root M (bu y)) = 0 := fun r₀ hn0 => by
           by_contra hne
           by_cases hp7 : p = 7
           · subst hp7
             set B : ℤ := (7 : ℤ) ^ (a - 1)
             have hA7 : (7 : ℤ) ^ a = B * 7 := by dsimp [B]; rw [← pow_succ,
               Nat.sub_add_cancel ha1]
             have hBr : B ∣ r₀ := by
               by_contra hBn
               let C1 := univ.filter (fun y => B ∣ ru y - r₀)
               have hdjC : Disjoint C1 (C1.image flip) := by
                 rw [g6 (fun w => dvd_trans (pow_dvd_pow 7 (sub_le a 1))
                   (aV (by norm_num) w))]
                 refine disjoint_left.mpr fun y h₁ h₂ => hBn ?_
                 exact (Coprime.isCoprime ((by norm_num : Coprime 7 2).pow_left
                   (a - 1))).dvd_of_dvd_mul_left (by
                   have := dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
                   rwa [show ru y - -r₀ - (ru y - r₀) = 2 * r₀ by ring1] at this)
               have := (BE C1 hdjC).2
               have : 7 ≤ C1.card := ((bJ r₀ hne).2).trans (card_le_card fun y hy =>
                 mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
               omega
             rcases hBr with ⟨q₀, hq₀⟩
             have hf0 : (∑ y ∈ R with (7 : ℤ) ^ a ∣ ru y - 0, root M (bu y)) ≠ 0 := by
               intro h0; apply hne
               rw [show r₀ = 0 + q₀ * B by linarith]; have h0q :=
                 hsl 0 q₀; simp only [cast_ofNat] at h0q; exact h0q.trans h0
             have nS := e6 (by norm_num : 0 < 7) ha1 ru 0
             let c : ℕ → ℕ := fun t => (FU ((t : ℤ) * B)).card
             have aH : ∀ t < 7, 1 ≤ c t := fun t ht =>
               (by simpa using (bJ 0 hf0).1 t (mem_range.mpr ht) :
                 1 ≤ (R.filter (fun y => (7 : ℤ) ^ a ∣ ru y - (t : ℤ) * B)).card).trans
                   (card_le_card fun y hy => mem_filter.mpr
                     ⟨mem_univ _, (mem_filter.mp hy).2⟩)
             have kJ : ∀ (t : ℕ),
               t ≤ 7 → (FU ((t : ℤ) * B)).image flip = FU (((7 - t : ℕ) : ℤ) * B) :=
               fun t ht => (aN _).trans (by
                 have hd : (7 : ℤ) ^ a ∣ ((7 - t : ℕ) : ℤ) * B - -((t : ℤ) * B) :=
                   ⟨1, by rw [hA7, Nat.cast_sub ht]; push_cast; ring1⟩
                 ext y; simp only [FU, mem_filter, mem_univ, true_and]
                 exact ⟨fun h => by simpa using dvd_sub h hd,
                   fun h => by have := dvd_add h hd; rwa [sub_add_sub_cancel] at this⟩)
             have cL : ∀ (t : ℕ), t ≤ 7 → c (7 - t) = c t := fun t ht => by
               dsimp [c]; rw [← kJ t ht, cZ]
             have hctot : ∑ t ∈ range 7, c t ≤ 10 := by
               have := (card_le_card (subset_univ
                 ((range 7).biUnion fun t => FU (0 + (t : ℤ) * B)))).trans
                 (by simp [TenIdx] : (univ : Finset TenIdx).card ≤ 10)
               rw [card_biUnion (by simpa only [FU, B, cast_pow, cast_ofNat] using nS)] at this
               simpa [c] using this
             simp only [sum_range_succ, sum_range_zero, zero_add,
               show (6 : ℕ) = 7 - 1 from rfl, show (5 : ℕ) = 7 - 2 from rfl,
               show (4 : ℕ) = 7 - 3 from rfl, cL 1 (by omega), cL 2 (by omega),
               cL 3 (by omega)] at hctot
             have := aH 0 (by omega); have := aH 1 (by omega)
             have := aH 2 (by omega); have := aH 3 (by omega)
             have aQ : ∀ t : ℕ, 1 ≤ t → t ≤ 6 → c t = 1 →
                 ∃ y ∈ FU ((t : ℤ) * B), (∑ w ∈ R with (7 : ℤ) ^ a ∣ ru w - 0, root M (bu w)) =
                   root M (bu y) := fun t _ _ h1 => by
               obtain ⟨y, hy⟩ := card_eq_one.mp h1; have hyR : y ∈ R := by
                 obtain ⟨w, hw⟩ := card_pos.mp ((bJ 0 hf0).1 t (mem_range.mpr (by omega)))
                 have hwF : w ∈ FU ((t : ℤ) * B) := mem_filter.mpr ⟨mem_univ _,
                   by simpa using (mem_filter.mp hw).2⟩
                 rw [hy, mem_singleton] at hwF; exact hwF ▸ (mem_filter.mp hw).1
               refine ⟨y, by simp [hy], ?_⟩
               have hR1 : R.filter (fun w => (7 : ℤ) ^ a ∣ ru w - (t : ℤ) * B) = {y} := by
                 ext w; have hw : (7 : ℤ) ^ a ∣ ru w - t * B ↔ w = y := by
                   simpa [FU] using Finset.ext_iff.mp hy w
                 simp only [mem_filter, hw, mem_singleton]
                 exact ⟨And.right, fun h => ⟨h.symm ▸ hyR, h⟩⟩
               have h0s := hsl 0 t; simp only [cast_ofNat, zero_add] at h0s
               rw [← h0s, hR1, sum_singleton]
             have hc02 : 2 ≤ c 0 := by
               by_contra hlt
               obtain ⟨y, hy⟩ := card_eq_one.mp (by omega : c 0 = 1)
               have hy0 : y ∈ FU (((0 : ℕ) : ℤ) * B) := hy ▸ Finset.mem_singleton_self y
               simp only [Nat.cast_zero, zero_mul] at hy; have hf : flip y ∈ FU 0 := by
                 have h1 : flip y ∈ (FU (((0 : ℕ) : ℤ) * B)).image flip := mem_image_of_mem _ hy0
                 rw [kJ 0 (by omega)] at h1; obtain ⟨q, hq⟩ := (mem_filter.mp h1).2
                 exact mem_filter.mpr ⟨mem_univ _, q + 1, by push_cast at hq ⊢; linarith⟩
               rw [hy, mem_singleton] at hf; rcases y with ⟨_, _|_⟩ <;> simp [flip] at hf
             obtain ⟨s₁, s₂, hs1, hs12, hs2, cs1, cs2⟩ :
                 ∃ s₁ s₂, 1 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 3 ∧ c s₁ = 1 ∧ c s₂ = 1 := by
               by_cases q1 : c 1 = 1
               · exact if q2 : c 2 = 1 then ⟨1, 2, by omega, by omega, by omega, q1, q2⟩
                   else ⟨1, 3, by omega, by omega, by omega, q1, by omega⟩
               · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega⟩
             obtain ⟨y₁, hy1, hb1⟩ := aQ s₁ hs1 (by omega) cs1
             obtain ⟨y₂, hy2, hb₂⟩ := aQ s₂ (by omega) (by omega) cs2
             obtain ⟨z₁, hz1, hg1⟩ := aQ (7 - s₁) (by omega) (by omega) ((cL s₁
               (by omega)).symm ▸ cs1)
             have hez1 : z₁ = flip y₁ := by
               have hc6 : c (7 - s₁) = 1 := by rw [cL s₁ (by omega)]; exact cs1
               have hf1 := mem_image_of_mem flip hy1; rw [kJ s₁ (by omega)] at hf1
               exact Finset.card_le_one_iff.mp hc6.le hz1 hf1
             obtain ⟨z₂, hz2, hg2⟩ := aQ (7 - s₂) (by omega) (by omega) ((cL s₂
               (by omega)).symm ▸ cs2)
             have hez2 : z₂ = flip y₂ := by
               have hf2 := mem_image_of_mem flip hy2; rw [kJ s₂ (by omega)] at hf2
               have hc6 : c (7 - s₂) = 1 := by rw [cL s₂ (by omega)]; exact cs2
               exact Finset.card_le_one_iff.mp hc6.le hz2 hf2
             have hj : y₁.1 = y₂.1 := by
               have hbm : ∀ w,
                 root M (bu w) * root M (bu (flip w)) = root 5 (4 * (w.1.val : ℤ)) := fun w => by
                 have hm1 := j6 hz0 w
                 rw [heu w, heu (flip w), mul_mul_mul_comm, ← r_ad, ← r_ad,
                   add_comm (ru w), (rt1 (pow_pos (by norm_num : 0 < 7) a) _).mpr (aV
                     (by norm_num) w), one_mul, r_ad] at hm1
                 exact hm1
               have heq5 : root 5 (4 * (y₁.1.val : ℤ)) = root 5 (4 * (y₂.1.val : ℤ)) := by
                 rw [← hbm y₁, ← hbm y₂, ← hez1, ← hez2, ← hb1, ← hb₂, ← hg1, ← hg2]
               rcases (rt_e (by norm_num : 0 < 5) _ _).mp heq5 with ⟨q, hq⟩
               have := y₁.1.isLt; have := y₂.1.isLt; exact Fin.ext (by omega)
             have cO : y₁ = y₂ ∨ flip y₁ = y₂ := by
               rcases y₁ with ⟨ja, ba⟩; rcases y₂ with ⟨jb, bb⟩
               dsimp at hj; subst hj; cases ba <;> cases bb <;> simp [flip]
             rcases cO with rfl|hfl12
             · exact disjoint_left.mp (nS (mem_range.mpr (by omega) : s₁ ∈ _) (mem_range.mpr
                                                              (by omega) : s₂ ∈ _) (by omega))
                 (by simpa [FU, B] using hy1) (by simpa [FU, B] using hy2)
             · exact disjoint_left.mp (nS (mem_range.mpr
                 (by omega) : 7 - s₁ ∈ _) (mem_range.mpr (by omega) : s₂ ∈ _) (by omega))
                 (by simpa [FU, B, hez1, hfl12] using hz1) (by simpa [FU, B] using hy2)
           · have hp11 : 11 ≤ p := by
               by_contra hlt
               have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by
                 have := hp.two_le; omega
               have hnc : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := ⟨fun h => by
                 have := (h ▸ hp).eq_one_or_self_of_dvd 2 ⟨2, rfl⟩; omega,
                 fun h => by have := (h ▸ hp).eq_one_or_self_of_dvd 2 ⟨3, rfl⟩; omega,
                 fun h => by have := (h ▸ hp).eq_one_or_self_of_dvd 2 ⟨4, rfl⟩; omega,
                 fun h => by have := (h ▸ hp).eq_one_or_self_of_dvd 3 ⟨3, rfl⟩; omega,
                 fun h => by have := (h ▸ hp).eq_one_or_self_of_dvd 2 ⟨5, rfl⟩; omega⟩
               omega
             have := (bJ r₀ hne).2
             have : (R.filter (fun x => (p : ℤ) ^ (a - 1) ∣ ru x - r₀)).card ≤ 10 :=
               (Finset.card_le_univ _).trans (by simp [TenIdx])
             omega
         have hdj : Disjoint (FU (ru x)) ((FU (ru x)).image flip) := by
           rw [aN]; refine disjoint_left.mpr fun y h₁ h₂ => hnd ?_
           exact (Coprime.isCoprime ((hp.coprime_iff_not_dvd.mpr fun h =>
             hp2 ((prime_two.dvd_iff_eq hp.ne_one).mp h).symm).pow_left a)).dvd_of_dvd_mul_left
               (by have := dvd_sub (mem_filter.mp h₂).2 (mem_filter.mp h₁).2; rwa [show ru y -
                    -ru x - (ru y - ru x) = 2 * ru x by ring1] at this)
         exact aS (FU (ru x)) hdj (hFU_τ hp2 _) (by rw [aN]; exact hFU_τ hp2 _)
           ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, hxR⟩⟩
           (aL _ (kZ _ hnd)) (by rw [aN]; exact aL _ (kZ _ (by simpa using hnd)))
 refine upgrade_pow_sixty hz0 BA hpf hsumR hτ hτ_ev hRne fun x hxR => ?_
 rw [← orderOf_dvd_iff_pow_eq_one]
 have hdK : orderOf (pentTerm z x) ∣ 20 * N := orderOf_dvd_iff_pow_eq_one.mpr (d7 x)
 have kF : 0 < orderOf (pentTerm z x) := Nat.pos_of_dvd_of_pos hdK hK
 rw [← Nat.factorization_le_iff_dvd kF.ne' (by norm_num)]
 intro p; by_cases hp : p.Prime; swap; · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
 set a := (20 * N).factorization p; rcases Nat.eq_zero_or_pos a with ha0|hapos
 · have : (orderOf (pentTerm z x)).factorization p = 0 :=
     Nat.le_zero.mp (ha0 ▸ (Nat.factorization_le_iff_dvd kF.ne' hK.ne').mpr hdK p)
   simp [this]
 · set M := 20 * N / p ^ a
   have hndM : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hK.ne'
   have bB : 20 * N = p ^ a * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm
   have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at bB; omega
   have hd2 := orderOf_dvd_iff_pow_eq_one.mpr
     (nD p a M hp hapos hM (hp.coprime_iff_not_dvd.mpr hndM) bB x hxR)
   have cT : 0 < (p ^ a).gcd 60 := Nat.gcd_pos_of_pos_right _ (by norm_num)
   have hle := (Nat.factorization_le_iff_dvd kF.ne' (Nat.mul_pos cT hM).ne').mpr hd2 p
   rw [Nat.factorization_mul cT.ne' hM.ne',
     Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndM, add_zero] at hle
   exact hle.trans ((Nat.factorization_le_iff_dvd cT.ne' (by norm_num)).mpr
     (Nat.gcd_dvd_right _ _) p)

/-- Cyclic index shift `(shiftTuple k r) j = r (j + k)` of a five-tuple by `k : Fin 5`. -/
def shiftTuple (k : Fin 5) (r : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun j => r (j + k)

/-- The `6` positive-inradius sporadic generator tuples of type `((5 : 2) + 2 + 2)` in `{1..29}⁵`
(the first `4` lie inside the regular `5n`-gon; the last `2` have vertices outside). -/
def sporadicAsymPos : List (Fin 5 → ℕ) :=
  [![4,12,22,22,12],
   ![6,6,16,22,16],
   ![6,6,15,20,15],
   ![10,12,15,15,12],
   ![2,2,12,16,12],
   ![2,4,6,6,4]]

/-- The `8` positive-inradius sporadic generator tuples of type `(3 + 3 + 2 + 2)` in `{1..29}⁵`
(the first `5` lie inside the regular `5n`-gon; the last `3` have vertices outside). -/
def sporadicThreePos : List (Fin 5 → ℕ) :=
  [![6,6,10,12,10],
   ![6,12,20,20,12],
   ![9,13,19,19,13],
   ![6,10,15,15,10],
   ![10,10,15,18,15],
   ![1,1,7,9,7],
   ![1,1,17,27,17],
   ![3,7,11,11,7]]

/-- The `4` zero-inradius (concurrent five-chord) sporadic generator tuples of type `(3 + 3 + 2 +
2)` in `{1..29}⁵`. -/
def sporadicThreeZero : List (Fin 5 → ℕ) :=
  [![6,10,20,24,15],
   ![24,20,10,6,15],
   ![10,12,18,20,15],
   ![20,18,12,10,15]]
private def sIn : List (Fin 5 → ℕ) :=
 [![4,12,22,22,12],
  ![6,6,16,22,16],
  ![6,6,10,12,10],
  ![6,12,20,20,12],
  ![9,13,19,19,13],
  ![6,6,15,20,15],
  ![10,12,15,15,12],
  ![6,10,15,15,10],
  ![10,10,15,18,15]]
private def sOt : List (Fin 5 → ℕ) :=
 [![2,2,12,16,12],
  ![2,4,6,6,4],
  ![1,1,7,9,7],
  ![1,1,17,27,17],
  ![3,7,11,11,7]]
private def spAl : List (Fin 5 → ℕ) :=
 sIn ++ sOt
private lemma k9 (r : Fin 5 → ℕ) : shiftTuple 0 r = r := funext
   fun j => by simp [shiftTuple]
private lemma sh_a (a b : Fin 5) (r : Fin 5 → ℕ) :
   shiftTuple a (shiftTuple b r) = shiftTuple (a + b) r :=
 funext fun j => by dsimp [shiftTuple]; rw [add_assoc]
private def BL (r : Fin 5 → ℕ) (x : TenIdx) : ℕ :=
 if x.2 then (24 * x.1.val + r x.1) % 60 else (24 * x.1.val + 60 - r x.1) % 60
private lemma hV (r : Fin 5 → ℕ) (hr : ∀ j, r j ≤ 60) (x : TenIdx) :
   pentTerm (fun j => root 60 (r j : ℤ)) x = root 60 (BL r x : ℤ) := by
 rcases x with ⟨j, b⟩
 have hr5 : root 5 (2 * (j.val : ℤ)) = root 60 (24 * (j.val : ℤ)) := by
   rw [show (60 : ℕ) = 12 * 5 by norm_num,
     show 24 * (j.val : ℤ) = (12 : ℕ) * (2 * (j.val : ℤ)) by push_cast; ring1]
   exact (rml (by norm_num : 12 ≠ 0) 5 _).symm
 have hj := j.isLt; have hrj := hr j; cases b
 · simp only [pentTerm, BL, false_eq_true, ↓reduceIte, hr5, ← r_ng, ← r_ad]
   refine (rt_e (by norm_num) _ _).mpr ⟨(((24 * j.val + 60 - r j) / 60 : ℕ) : ℤ) - 1, ?_⟩
   have h2 := Int.ofNat_inj.mpr (mod_add_div (24 * j.val + 60 - r j) 60)
   push_cast [Nat.cast_sub (by have := hr j; omega : r j ≤ 24 * j.val + 60)] at h2 ⊢; linarith
 · simp only [pentTerm, BL, ↓reduceIte, hr5, ← r_ad]
   refine (rt_e (by norm_num) _ _).mpr ⟨(((24 * j.val + r j) / 60 : ℕ) : ℤ), ?_⟩
   have h2 := Int.ofNat_inj.mpr (mod_add_div (24 * j.val + r j) 60); push_cast at h2 ⊢; linarith
private def u0_ (a : ℕ) : ℤ :=
 if a % 12 = 0 ∨ a % 12 = 10 then 1 else if a % 12 = 4 ∨ a % 12 = 6 then -1 else 0
private def u1_ (a : ℕ) : ℤ :=
 if a % 12 = 1 ∨ a % 12 = 11 then 1 else if a % 12 = 5 ∨ a % 12 = 7 then -1 else 0
private def u2_ (a : ℕ) : ℤ :=
 if a % 12 = 2 ∨ a % 12 = 4 then 1 else if a % 12 = 8 ∨ a % 12 = 10 then -1 else 0
private def u3_ (a : ℕ) : ℤ :=
 if a % 12 = 3 ∨ a % 12 = 5 then 1 else if a % 12 = 9 ∨ a % 12 = 11 then -1 else 0
private lemma zs (a : ℕ) :
   root 12 (a : ℤ) = (u0_ a : ℂ) + (u1_ a : ℂ) * root 12 1 +
     (u2_ a : ℂ) * root 12 2 + (u3_ a : ℂ) * root 12 3 := by
 have dZ : root 12 (a : ℤ) = root 12 ((a % 12 : ℕ) : ℤ) :=
   (rt_e (by norm_num) _ _).mpr ⟨((a / 12 : ℕ) : ℤ), by
     have h2 := Int.ofNat_inj.mpr (mod_add_div a 12); push_cast at h2 ⊢; linarith⟩
 have h6 : ∀ k : ℤ, root 12 (k + 6) = -root 12 k := fun k => by
   simpa using r_ah (by norm_num : 0 < 6) k
 have h4 : root 12 4 = root 12 2 - 1 := by
   have hc : (root 12 2 + 1) * (root 12 2 ^ 2 - root 12 2 + 1) = 0 := by
     have h3 : root 12 2 ^ 3 = -1 := by
       rw [r_pw]; simpa [r_0] using h6 0
     linear_combination h3
   have hne : root 12 2 + 1 ≠ 0 := fun he => by
     have h1 : root 12 2 = root 12 6 := by
       have := h6 0; simp only [zero_add, r_0] at this; linear_combination he - this
     rcases (rt_e (by norm_num) _ _).mp h1 with ⟨q, hq⟩; omega
   have h0 := (mul_eq_zero.mp hc).resolve_left hne
   rw [show (4 : ℤ) = 2 * ((2 : ℕ) : ℤ) by norm_num, ← r_pw]; linear_combination h0
 have h5 : root 12 5 = root 12 3 - root 12 1 := by
   rw [show (5 : ℤ) = 4 + 1 by norm_num, r_ad, h4, sub_mul, one_mul, ← r_ad]; norm_num
 rw [dZ]; dsimp only [u0_, u1_, u2_, u3_]; have hlt : a % 12 < 12 := mod_lt a (by norm_num)
 set m := a % 12; clear_value m; interval_cases m <;> norm_num
 · exact r_0 12
 · linear_combination h4
 · linear_combination h5
 · simpa [r_0] using h6 0
 · simpa using h6 1
 · simpa using h6 2
 · simpa using h6 3
 · rw [show (10 : ℤ) = 4 + 6 by norm_num, h6, h4]; ring1
 · rw [show (11 : ℤ) = 5 + 6 by norm_num, h6, h5]; ring1
private lemma is3z {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * sqrt 3 = 0) :
   p = 0 ∧ q = 0 := by
 have hsq : p ^ 2 = 3 * q ^ 2 := by
   have hr : ((p : ℝ) ^ 2) = 3 * (q : ℝ) ^ 2 := by
     have : ((q : ℝ) * sqrt 3) ^ 2 = (-(p : ℝ)) ^ 2 := by congr 1; linarith
     rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this; linarith
   exact_mod_cast hr
 have hq0 : q = 0 := by
   by_contra hne
   have hnat : p.natAbs ^ 2 = 3 * q.natAbs ^ 2 := by
     have : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((3 * q.natAbs ^ 2 : ℕ) : ℤ) := by
       simp only [Nat.cast_mul, cast_ofNat, Int.natCast_pow, Int.natAbs_sq]; exact hsq
     exact_mod_cast this
   have nB : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
   have b8 : ∀ b : ℕ, b ≠ 0 → ∀ a : ℕ, a ^ 2 = 3 * b ^ 2 → False := fun b => by
     induction b using Nat.strong_induction_on with
     | h b ih =>
       intro hb a hab
       have hd3 : ∀ m : ℕ, (m * m) % 3 = 0 → 3 ∣ m := fun m hm => by
         rw [mul_mod] at hm; have : m % 3 < 3 := mod_lt m (by norm_num)
         rw [Nat.dvd_iff_mod_eq_zero]; interval_cases (m % 3) <;> omega
       rcases hd3 a (by rw [← sq, hab]; omega) with ⟨a', rfl⟩
       have hba : b ^ 2 = 3 * a' ^ 2 := by linarith
       rcases hd3 b (by rw [← sq, hba]; omega) with ⟨b', rfl⟩
       exact ih b' (by omega) (by omega) a' (by linarith)
   exact b8 q.natAbs nB p.natAbs hnat
 subst hq0; exact ⟨sq_eq_zero_iff.mp (by linarith : p ^ 2 = 0), rfl⟩
private lemma r12z {u₀ u₁ u₂ u₃ : ℤ}
   (h : (u₀ : ℂ) + (u₁ : ℂ) * root 12 1 + (u₂ : ℂ) * root 12 2 + (u₃ : ℂ) * root 12 3 = 0) :
   u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 := by
 have hri : ∀ k : ℤ, (root 12 k).re = cos (rp * (k : ℝ) / 6) ∧
     (root 12 k).im = sin (rp * (k : ℝ) / 6) := fun k => by
   have he : root 12 k = exp (((rp * (k : ℝ) / 6 : ℝ) : ℂ) * I) := by
     dsimp only [root]; congr 1; push_cast; ring1
   rw [he]; exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
 have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
 simp only [add_re, Complex.add_im, mul_re, Complex.mul_im, Complex.intCast_re,
   Complex.intCast_im, zero_mul, sub_zero, add_zero, zero_re, Complex.zero_im,
   (hri 1).1, (hri 1).2, (hri 2).1, (hri 2).2, (hri 3).1, (hri 3).2] at hre him
 rw [show rp * ((1 : ℤ) : ℝ) / 6 = rp / 6 by push_cast; ring1,
   show rp * ((2 : ℤ) : ℝ) / 6 = rp / 3 by push_cast; ring1,
   show rp * ((3 : ℤ) : ℝ) / 6 = rp / 2 by push_cast; ring1,
   Real.cos_pi_div_six, Real.cos_pi_div_three, cos_pi_div_two] at hre
 rw [show rp * ((1 : ℤ) : ℝ) / 6 = rp / 6 by push_cast; ring1,
   show rp * ((2 : ℤ) : ℝ) / 6 = rp / 3 by push_cast; ring1,
   show rp * ((3 : ℤ) : ℝ) / 6 = rp / 2 by push_cast; ring1,
   Real.sin_pi_div_six, Real.sin_pi_div_three, Real.sin_pi_div_two] at him
 obtain ⟨h02, h1⟩ := is3z (p := 2 * u₀ + u₂) (q := u₁) (by push_cast; linarith)
 obtain ⟨h13, h2⟩ := is3z (p := u₁ + 2 * u₃) (q := u₂) (by push_cast; linarith)
 exact ⟨by omega, h1, h2, by omega⟩
private lemma exp60_fiber_coords {r : Fin 5 → ℕ} (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29)
   (hsum : ∑ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x = 0) :
   ∀ f ∈ ([u0_, u1_, u2_, u3_] : List (ℕ → ℤ)), ∀ t < 5,
     (∑ x : TenIdx, if (3 * BL r x) % 5 = t then f (5 * BL r x) else 0) =
     (∑ x : TenIdx, if (3 * BL r x) % 5 = 0 then f (5 * BL r x) else 0) := by
 have hr60 : ∀ j, r j ≤ 60 := fun j => by have := (hr j).2; omega
 have hcrt : ∀ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x =
     root (5 ^ 1) (3 * (BL r x : ℤ)) * root 12 (5 * (BL r x : ℤ)) := fun x => by
   rw [hV r hr60 x, pow_one,
     show root 5 (3 * (BL r x : ℤ)) = root 60 (36 * (BL r x : ℤ)) from by
       simpa [← mul_assoc] using (rml (by norm_num : 12 ≠ 0) 5 (3 * (BL r x : ℤ))).symm,
     show root 12 (5 * (BL r x : ℤ)) = root 60 (25 * (BL r x : ℤ)) from by
       simpa [← mul_assoc] using (rml (by norm_num : 5 ≠ 0) 12 (5 * (BL r x : ℤ))).symm,
     ← r_ad]
   exact (rt_e (by norm_num) _ _).mpr ⟨-(BL r x : ℤ), by push_cast; ring1⟩
 have bI := j5 univ (p := 5) (a := 1) (M := 12)
   Nat.prime_five (by norm_num) (by norm_num) (by norm_num : Nat.gcd 5 12 = 1)
   (fun x => 3 * (BL r x : ℤ)) (fun x => 5 * (BL r x : ℤ))
   (by simpa only [← hcrt] using hsum) 0
 have heq : ∀ t < 5,
     (∑ x : TenIdx, if (3 * BL r x) % 5 = t then root 12 ((5 * BL r x : ℕ) : ℤ) else 0) =
     (∑ x : TenIdx, if (3 * BL r x) % 5 = 0 then root 12 ((5 * BL r x : ℕ) : ℤ) else 0) := by
   intro t ht
   have mD : ∀ (s : ℕ), s < 5 → (∑ i ∈ univ with (5 ^ 1 : ℤ) ∣ 3 * (BL r i : ℤ) - (s : ℤ),
         root 12 (5 * (BL r i : ℤ))) =
       ∑ x : TenIdx, if (3 * BL r x) % 5 = s then root 12 ((5 * BL r x : ℕ) : ℤ) else 0 := by
     intro s hs; rw [sum_filter]
     refine sum_congr rfl fun x _ => ?_
     have c8 : ((5 ^ 1 : ℤ) ∣ 3 * (BL r x : ℤ) - (s : ℤ)) ↔ (3 * BL r x) % 5 = s := by
       rw [pow_one, Int.dvd_iff_emod_eq_zero]
       have h3 : 3 * (BL r x : ℤ) = ((3 * BL r x : ℕ) : ℤ) := by push_cast; rfl
       rw [h3]; omega
     by_cases hc : (3 * BL r x) % 5 = s
     · rw [if_pos (c8.mpr hc), if_pos hc]; push_cast; rfl
     · rw [if_neg (mt c8.mp hc), if_neg hc]
   have hs := bI (t : ℤ); rw [← mD t ht, ← mD 0 (by norm_num)]; simpa using hs
 let F : (ℕ → ℤ) → ℕ → ℤ := fun f t =>
   ∑ x : TenIdx, if (3 * BL r x) % 5 = t then f (5 * BL r x) else 0
 have hlin : ∀ t < 5, ((F u0_ t - F u0_ 0 : ℤ) : ℂ) + ((F u1_ t - F u1_ 0 : ℤ) : ℂ) * root 12 1 +
     ((F u2_ t - F u2_ 0 : ℤ) : ℂ) * root 12 2 +
     ((F u3_ t - F u3_ 0 : ℤ) : ℂ) * root 12 3 = 0 := fun t ht => by
   have kL : ∀ s, (∑ x : TenIdx, if (3 * BL r x) % 5 = s then
       root 12 ((5 * BL r x : ℕ) : ℤ) else 0) =
       (F u0_ s : ℂ) + (F u1_ s : ℂ) * root 12 1 + (F u2_ s : ℂ) * root 12 2 +
       (F u3_ s : ℂ) * root 12 3 := fun s => by
     dsimp only [F]; push_cast; simp only [sum_mul, ← sum_add_distrib]
     refine sum_congr rfl fun x _ => ?_
     split_ifs <;> [exact zs (5 * BL r x); simp]
   have h0 := sub_eq_zero.mpr (heq t ht); rw [kL t, kL 0] at h0; push_cast; linear_combination h0
 intro f hf t ht
 obtain ⟨e0, e1, e2, e3⟩ := r12z (hlin t ht)
 simp only [List.mem_cons, not_mem_nil, or_false] at hf
 rcases hf with rfl|rfl|rfl|rfl <;>
   [exact sub_eq_zero.mp e0; exact sub_eq_zero.mp e1; exact sub_eq_zero.mp e2; exact
   sub_eq_zero.mp e3]
private lemma itn (t : ℕ) : (∀ x : ℕ, x % 5 = t ↔ t = x % 5) ∧
   (∀ x : ℕ, (if t = x then (-1:ℤ) else 0) = -(if t = x then 1 else 0)) ∧
   (∀ x : ℕ, (if t = x then (-2:ℤ) else 0) = -2 * (if t = x then 1 else 0)) ∧
   (∀ x : ℕ, (if t = x then (2:ℤ) else 0) = 2 * (if t = x then 1 else 0)) :=
 ⟨fun _ => eq_comm, fun _ => by split_ifs <;> rfl, fun _ => by split_ifs <;> rfl,
                                                                fun _ => by split_ifs <;> rfl⟩
private def jT_ (f : ℕ → ℤ) (j : Fin 5) (k t : ℕ) : ℤ :=
 (if (2 * j.val + 3 * k) % 5 = t then f (5 * k) else 0) +
 (if (2 * j.val + 3 * (60 - k)) % 5 = t then f (5 * (60 - k)) else 0)
private lemma fejC {r : Fin 5 → ℕ} (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29)
   {f : ℕ → ℤ} (hf : ∀ a, f (a + 12) = f a) (t : ℕ) :
   (∑ x : TenIdx, if (3 * BL r x) % 5 = t then f (5 * BL r x) else 0) =
   ∑ j : Fin 5, jT_ f j (r j) t := by
 have gN : ∀ a b : ℕ, a % 12 = b % 12 → f a = f b := fun a b h => by
   have aP : ∀ m c, f (c + 12 * m) = f c := fun m => by
     induction m with
     | zero => simp
     | succ m ih => intro c; rw [show c + 12 * (m + 1) = (c + 12 * m) + 12 by ring1, hf, ih]
   rw [← mod_add_div a 12, ← mod_add_div b 12, aP, aP, h]
 rw [sum_prod_type]; refine sum_congr rfl fun j _ => ?_
 rw [sum_bool]; simp only [jT_, BL, ↓reduceIte, false_eq_true]; have := hr j; have := j.isLt
 have c1 : (3 * ((24 * j.val + r j) % 60)) % 5 = (2 * j.val + 3 * r j) % 5 := by omega
 have c2 : (3 * ((24 * j.val + 60 - r j) % 60)) % 5 = (2 * j.val + 3 * (60 - r j)) % 5 := by omega
 have p1 := gN (5 * ((24 * j.val + r j) % 60)) (5 * r j) (by omega)
 have p2 := gN (5 * ((24 * j.val + 60 - r j) % 60)) (5 * (60 - r j)) (by omega)
 exact congr_arg₂ (· + ·) (by rw [c1, p1]) (by rw [c2, p2])
private lemma g9 (j : Fin 5) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 29) (t : ℕ) :
   (k % 2 = 1 → jT_ u0_ j k t = 0 ∧ jT_ u2_ j k t = 0) ∧
   (k % 2 = 0 → jT_ u1_ j k t = 0 ∧ jT_ u3_ j k t = 0) := by
 have h1 : k % 2 = 1 → u0_ (5 * k) = 0 ∧ u0_ (5 * (60 - k)) = 0 ∧
     u2_ (5 * k) = 0 ∧ u2_ (5 * (60 - k)) = 0 := fun ho => by
   rcases hk with ⟨h1, h2⟩; interval_cases k <;> first | omega | norm_num [u0_, u2_]
 have h0 : k % 2 = 0 → u1_ (5 * k) = 0 ∧ u1_ (5 * (60 - k)) = 0 ∧
     u3_ (5 * k) = 0 ∧ u3_ (5 * (60 - k)) = 0 := fun he => by
   rcases hk with ⟨h1, h2⟩; interval_cases k <;> first | omega | norm_num [u1_, u3_]
 exact ⟨fun ho => by obtain ⟨a, b, c, d⟩ := h1 ho; simp [jT_, a, b, c, d],
        fun he => by obtain ⟨a, b, c, d⟩ := h0 he; simp [jT_, a, b, c, d]⟩
private lemma zk (j : Fin 5) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 29) :
   (∑ t ∈ range 5, jT_ u2_ j k t) = 0 := by
 dsimp only [jT_]; rw [sum_add_distrib, sum_ite_eq, sum_ite_eq,
   if_pos (mem_range.mpr (mod_lt _ (by norm_num))),
   if_pos (mem_range.mpr (mod_lt _ (by norm_num)))]
 dsimp only [u2_]; split_ifs <;> omega
private lemma ze (f : ℕ → ℤ) (s j : Fin 5) (k t : ℕ) :
   jT_ f j k ((t + 2 * s.val) % 5) = jT_ f (j - s) k (t % 5) := by
 have := j.isLt; have := s.isLt
 have hs : (j - s).val = (j.val + 5 - s.val) % 5 := by rw [val_sub]; omega
 dsimp only [jT_]; rw [hs]; have e1 : ((2 * j.val + 3 * k) % 5 = (t + 2 * s.val) % 5) ↔
     ((2 * ((j.val + 5 - s.val) % 5) + 3 * k) % 5 = t % 5) := by omega
 have e2 : ((2 * j.val + 3 * (60 - k)) % 5 = (t + 2 * s.val) % 5) ↔
     ((2 * ((j.val + 5 - s.val) % 5) + 3 * (60 - k)) % 5 = t % 5) := by omega
 simp only [e1, e2]
private lemma ou1t (j : Fin 5) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 29) (t : ℕ) (ht : t < 5) :
   jT_ u1_ j k t = (if k = 5 then (if t = (2 * j.val) % 5 then 2 else 0)
      else if k = 25 then (if t = (2 * j.val) % 5 then -2 else 0)
      else if k = 7 ∨ k = 17 then (if t = (2 * j.val + 1) % 5 ∨ t = (2 * j.val +
        4) % 5 then 1 else 0)
      else if k = 13 ∨ k = 23 then (if t = (2 * j.val + 1) % 5 ∨ t = (2 * j.val +
        4) % 5 then -1 else 0)
      else if k = 19 ∨ k = 29 then (if t = (2 * j.val + 2) % 5 ∨ t = (2 * j.val +
        3) % 5 then 1 else 0)
      else if k = 1 ∨ k = 11 then (if t = (2 * j.val + 2) % 5 ∨ t = (2 * j.val +
        3) % 5 then -1 else 0)
      else 0) := by
 by_cases hke : k % 2 = 0
 · have h0 : ∀ a, a % 2 = 0 → u1_ a = 0 := fun a ha => by dsimp [u1_]; split_ifs <;> omega
   have hne : k≠5 ∧ k≠25 ∧ k≠7 ∧ k≠17 ∧ k≠13 ∧ k≠23 ∧ k≠19 ∧ k≠29 ∧ k≠1 ∧ k≠11 := by omega
   dsimp only [jT_]; rw [h0 _ (by omega), h0 _ (by omega)]
   simp only [hne, or_self, ↓reduceIte, ite_self, add_zero]
 · have hm : ∀ a, (2 * j.val + a) % 5 = (2 * j.val + a % 5) % 5 := fun _ => by omega
   have hkm : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨
     k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 := by omega
   clear hk hke; dsimp only [jT_, u1_]
   rcases hkm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   all_goals rw [hm (3 * _), hm (3 * _)]
   all_goals norm_num only [or_self, or_true, true_or, ↓reduceIte, ite_self, add_zero, zero_add]
   all_goals exact (by
     rcases (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl)
private lemma zD (j : Fin 5) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 29) (t : ℕ) (_ht : t < 5) :
   jT_ u1_ j k t + 2 * jT_ u3_ j k t =
     (if k = 3 then (if t = (2 * j.val + 4) % 5 then 2 else 0) - (if t = (2 * j.val +
       1) % 5 then 2 else 0)
      else if k = 27 then (if t = (2 * j.val + 1) % 5 then 2 else 0) - (if t = (2 * j.val +
        4) % 5 then 2 else 0)
      else if k = 9 then (if t = (2 * j.val + 3) % 5 then 2 else 0) - (if t = (2 * j.val +
        2) % 5 then 2 else 0)
      else if k = 21 then (if t = (2 * j.val + 2) % 5 then 2 else 0) - (if t = (2 * j.val +
        3) % 5 then 2 else 0)
      else if k = 1 ∨ k = 19 then (if t = (2 * j.val + 3) % 5 then 1 else 0) - (if t = (2 * j.val +
        2) % 5 then 1 else 0)
      else if k = 11 ∨ k = 29 then (if t = (2 * j.val + 2) % 5 then 1 else 0) - (if t = (2 *
        j.val + 3) % 5 then 1 else 0)
      else if k = 7 ∨ k = 13 then (if t = (2 * j.val + 4) % 5 then 1 else 0) - (if t = (2 * j.val +
        1) % 5 then 1 else 0)
      else if k = 17 ∨ k = 23 then (if t = (2 * j.val + 1) % 5 then 1 else 0) - (if t = (2 *
        j.val + 4) % 5 then 1 else 0)
      else 0) := by
 by_cases hke : k % 2 = 0
 · have h0 : ∀ a, a % 2 = 0 → u1_ a = 0 ∧ u3_ a = 0 := fun a _ => by
     dsimp [u1_, u3_]; constructor <;> (split_ifs <;> omega)
   dsimp only [jT_]
   have hne : k≠1 ∧ k≠3 ∧ k≠7 ∧ k≠9 ∧ k≠11 ∧ k≠13 ∧ k≠17 ∧ k≠19 ∧ k≠21 ∧ k≠23 ∧ k≠27 ∧ k≠29 :=
     by omega
   rw [(h0 _ (by omega)).1, (h0 _ (by omega)).1, (h0 _ (by omega)).2, (h0 _ (by omega)).2]
   simp only [hne, or_self, ↓reduceIte]; norm_num
 · have hm : ∀ a, (2 * j.val + a) % 5 = (2 * j.val + a % 5) % 5 := fun _ => by omega
   have hj : j.val < 5 := j.isLt
   have hkm : (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) ∨ (k = 17 ∨ k =
     19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29) := by omega
   clear hk hke; dsimp only [jT_, u1_, u3_]
   rcases hkm with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
     (rw [hm (3 * _), hm (3 * _)]; norm_num only [reduceMul, Nat.reduceSub, reduceMod,
       reduceEqDiff, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
       if_false, mul_zero, add_zero, zero_add]; split_ifs <;> omega)
private lemma EE {v1 v2 : ℕ}
   (hv : (v1 = 0 ∨ v1 = 1 ∨ v1 = 2 ∨ v1 = 3 ∨ v1 = 4) ∧
     (v2 = 0 ∨ v2 = 1 ∨ v2 = 2 ∨ v2 = 3 ∨ v2 = 4))
   (hne : v1 ≠ v2) {z1 x1 y1 z2 x2 y2 : ℤ}
   (d1 : z1 = 0 ∨ x1 = 0) (d2 : z2 = 0 ∨ x2 = 0) (f : ℕ → ℤ)
   (hf : ∀ t, f t = (if t = 2 * v1 % 5 then z1
       else if t = (2 * v1 + 1) % 5 ∨ t = (2 * v1 + 4) % 5 then x1 else y1) +
     (if t = 2 * v2 % 5 then z2
       else if t = (2 * v2 + 1) % 5 ∨ t = (2 * v2 + 4) % 5 then x2 else y2))
   (e1 : f 1 = f 0) (e2 : f 2 = f 0) (e3 : f 3 = f 0) (e4 : f 4 = f 0) :
   (z1 = 0 ∧ x1 = 0 ∧ y1 = 0) ∧ (z2 = 0 ∧ x2 = 0 ∧ y2 = 0) := by
 simp only [hf] at e1 e2 e3 e4; clear hf f
 rcases hv with ⟨rfl|rfl|rfl|rfl|rfl, rfl|rfl|rfl|rfl|rfl⟩
 all_goals first | exact (hne rfl).elim | (
   simp only [reduceMul, Nat.reduceAdd, reduceMod, reduceEqDiff,
     or_false, or_true, ↓reduceIte] at e1 e2 e3 e4
   omega)
private lemma o15f (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 29) (ho : k % 2 = 1)
   (z1 : (if k = 5 then 2 else if k = 25 then -2 else 0) = 0)
   (z2 : (if k = 7 ∨ k = 17 then (1 : ℤ) else if k = 13 ∨ k = 23 then -1 else 0) = 0)
   (z3 : (if k = 19 ∨ k = 29 then (1 : ℤ) else if k = 1 ∨ k = 11 then -1 else 0) = 0)
   (z4 : (if k = 3 then 1 else if k = 27 then -1 else 0) = 0)
   (z5 : (if k = 9 then 1 else if k = 21 then -1 else 0) = 0) :
   k = 15 := by split_ifs at z1 z2 z3 z4 z5 <;> omega
private lemma ol15 {r : Fin 5 → ℕ} (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29)
   (h1 : ∀ t < 5, (∑ j : Fin 5, jT_ u1_ j (r j) t) = ∑ j : Fin 5, jT_ u1_ j (r j) 0)
   (h3 : ∀ t < 5, (∑ j : Fin 5, jT_ u3_ j (r j) t) = ∑ j : Fin 5, jT_ u3_ j (r j) 0)
   {j1 j2 : Fin 5} (heven : ∀ j, j ≠ j1 → j ≠ j2 → r j % 2 = 0) :
   (r j1 % 2 = 1 → r j1 = 15) ∧ (r j2 % 2 = 1 → r j2 = 15) := by
 have hsum : ∀ f, f = u1_ ∨ f = u3_ → ∀ t < 5,
     jT_ f j1 (r j1) t + (if j2 = j1 then 0 else jT_ f j2 (r j2) t) =
     ∑ j : Fin 5, jT_ f j (r j) t := fun f hf t _ => by
   have hz : ∀ j, j ≠ j1 → j ≠ j2 → jT_ f j (r j) t = 0 := fun j n1 n2 => by
     have hp := (g9 j (hr j) t).2 (heven j n1 n2)
     rcases hf with rfl|rfl <;> [exact hp.1; exact hp.2]
   by_cases h12 : j2 = j1
   · subst h12; rw [if_pos rfl, add_zero, sum_eq_single j2
       (fun j _ h => hz j h h) (fun h => (h (mem_univ _)).elim)]
   · have gO : (∑ x ∈ ({j1, j2} : Finset (Fin 5)), jT_ f x (r x) t) =
         jT_ f j1 (r j1) t + jT_ f j2 (r j2) t :=
       sum_pair (f := fun x => jT_ f x (r x) t) (Ne.symm h12)
     rw [if_neg h12, ← gO]; exact Finset.sum_subset (subset_univ _) fun j _ hj => by
       simp only [mem_insert, mem_singleton, not_or] at hj; exact hz j hj.1 hj.2
 let uz : ℕ → ℤ := fun k => if k = 5 then 2 else if k = 25 then -2 else 0
 let ux : ℕ → ℤ := fun k => if k = 7 ∨ k = 17 then 1 else if k = 13 ∨ k = 23 then -1 else 0
 let uy : ℕ → ℤ := fun k => if k = 19 ∨ k = 29 then 1 else if k = 1 ∨ k = 11 then -1 else 0
 have aJ : ∀ (j : Fin 5) k, 1 ≤ k ∧ k ≤ 29 → ∀ t < 5, jT_ u1_ j k t =
     (if t = (2 * j.val) % 5 then uz k else if t = (2 * j.val + 1) % 5 ∨ t = (2 * j.val + 4) % 5
      then ux k else uy k) := fun j k hk t ht => by
   rw [ou1t j hk t ht]; have := j.isLt
   by_cases h1 : k = 5;
   · simp only [h1, uz, ux, uy, reduceEqDiff, or_self, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl
   by_cases h2 : k = 25;
   · simp only [h2, uz, ux, uy, reduceEqDiff, or_self, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl
   by_cases h3 : k = 7 ∨ k = 17;
   · rcases h3 with rfl|rfl <;>
       (simp only [uz, ux, uy, reduceEqDiff, or_self, or_false, false_or, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl)
   by_cases h4 : k = 13 ∨ k = 23;
   · rcases h4 with rfl|rfl <;>
       (simp only [uz, ux, uy, reduceEqDiff, or_self, or_false, false_or, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl)
   by_cases h5 : k = 19 ∨ k = 29;
   · rcases h5 with rfl|rfl <;>
       (simp only [uz, ux, uy, reduceEqDiff, or_self, or_false, false_or, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl)
   by_cases h6 : k = 1 ∨ k = 11;
   · rcases h6 with rfl|rfl <;>
       (simp only [uz, ux, uy, reduceEqDiff, or_self, or_false, false_or, ↓reduceIte]; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;> rfl)
   simp only [uz, ux, uy, h1, h2, h3, h4, h5, h6, ↓reduceIte, ite_self]
 have bH : ∀ t < 5, jT_ u1_ j1 (r j1) t + (if j2 = j1 then 0 else jT_ u1_ j2 (r j2) t) =
     jT_ u1_ j1 (r j1) 0 + (if j2 = j1 then 0 else jT_ u1_ j2 (r j2) 0) :=
   fun t ht => by
     rw [hsum u1_ (Or.inl rfl) t ht, hsum u1_ (Or.inl rfl) 0 (by norm_num), h1 t ht]
 have hub : ∀ k, uz k = 0 ∨ ux k = 0 := fun k => by
   dsimp only [uz, ux]; split_ifs <;> omega
 have hu0 : (uz (r j1) = 0 ∧ ux (r j1) = 0 ∧ uy (r j1) = 0) ∧
     (uz (r j2) = 0 ∧ ux (r j2) = 0 ∧ uy (r j2) = 0) := by
   have a1 := bH 1 (by norm_num); have a2 := bH 2 (by norm_num)
   have a3 := bH 3 (by norm_num); have a4 := bH 4 (by norm_num)
   simp only [aJ j1 (r j1) (hr j1) 0 (by norm_num), aJ j1 (r j1) (hr j1) 1 (by norm_num),
     aJ j1 (r j1) (hr j1) 2 (by norm_num), aJ j1 (r j1) (hr j1) 3 (by norm_num),
     aJ j1 (r j1) (hr j1) 4 (by norm_num), aJ j2 (r j2) (hr j2) 0 (by norm_num),
     aJ j2 (r j2) (hr j2) 1 (by norm_num), aJ j2 (r j2) (hr j2) 2 (by norm_num),
     aJ j2 (r j2) (hr j2) 3 (by norm_num), aJ j2 (r j2) (hr j2) 4 (by norm_num)] at a1 a2 a3 a4
   have d1 := hub (r j1); have d2 := hub (r j2)
   set z1 := uz (r j1); set x1 := ux (r j1); set y1 := uy (r j1)
   set z2 := uz (r j2); set x2 := ux (r j2); set y2 := uy (r j2)
   by_cases h12 : j2 = j1
   · subst h12; simp only [↓reduceIte, add_zero] at a1 a2 a3 a4
     fin_cases j2 <;> (norm_num at a1 a2 a3 a4; omega)
   · simp only [if_neg h12] at a1 a2 a3 a4
     have hne : j1.val ≠ j2.val := val_ne_of_ne (Ne.symm h12)
     have i1 := j1.isLt; have i2 := j2.isLt
     set v1 := j1.val; set v2 := j2.val; clear_value v1 v2 z1 x1 y1 z2 x2 y2
     clear aJ bH hub hr h1 h3 heven h12
     have hv : (v1 = 0 ∨ v1 = 1 ∨ v1 = 2 ∨ v1 = 3 ∨ v1 = 4) ∧ (v2 = 0 ∨ v2 = 1 ∨ v2 = 2 ∨ v2 = 3 ∨
       v2 = 4) := ⟨by omega, by omega⟩
     exact EE hv hne d1 d2 _ (fun _ => rfl) a1 a2 a3 a4
 let vx : ℕ → ℤ := fun k => if k = 3 then 1 else if k = 27 then -1 else 0
 let vy : ℕ → ℤ := fun k => if k = 9 then 1 else if k = 21 then -1 else 0
 have cD : ∀ (j : Fin 5) (k : ℕ), 1 ≤ k ∧ k ≤ 29 → uz k = 0 ∧ ux k = 0 ∧ uy k = 0 → ∀ t < 5,
     jT_ u3_ j k t =
       (if t = (2 * j.val + 4) % 5 then vx k else if t = (2 * j.val + 1) % 5 then -vx k
        else if t = (2 * j.val + 3) % 5 then vy k else if t = (2 * j.val + 2) % 5 then -vy k
        else 0) := fun j k hk hz t ht => by
   have h2 := zD j hk t ht; have := j.isLt; have h0' : jT_ u1_ j k t = 0 := by
     rw [aJ j k hk t ht, hz.1, hz.2.1, hz.2.2]; simp only [ite_self]
   rw [h0', zero_add] at h2
   by_cases e1 : k = 3;
   · simp only [e1, vx, vy, reduceEqDiff, ↓reduceIte] at h2 ⊢; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
       (dsimp only [isValue] at h2 ⊢; omega)
   by_cases e2 : k = 27;
   · simp only [e2, vx, vy, reduceEqDiff, ↓reduceIte] at h2 ⊢; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
       (dsimp only [isValue] at h2 ⊢; omega)
   by_cases e3 : k = 9;
   · simp only [e3, vx, vy, reduceEqDiff, ↓reduceIte] at h2 ⊢; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
       (dsimp only [isValue] at h2 ⊢; omega)
   by_cases e4 : k = 21;
   · simp only [e4, vx, vy, reduceEqDiff, ↓reduceIte] at h2 ⊢; rcases
       (by omega : t=0∨t=1∨t=2∨t=3∨t=4) with rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
       (dsimp only [isValue] at h2 ⊢; omega)
   have hno : ¬(k = 1 ∨ k = 19) ∧ ¬(k = 11 ∨ k = 29) ∧ ¬(k = 7 ∨ k = 13) ∧ ¬(k = 17 ∨ k = 23) := by
     refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro (rfl|rfl) <;> norm_num [uz, ux, uy] at hz)
   simp only [vx, vy, e1, e2, e3, e4, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2, ↓reduceIte, neg_zero,
     ite_self] at h2 ⊢; omega
 have bS : ∀ t < 5, jT_ u3_ j1 (r j1) t + (if j2 = j1 then 0 else jT_ u3_ j2 (r j2) t) =
     jT_ u3_ j1 (r j1) 0 + (if j2 = j1 then 0 else jT_ u3_ j2 (r j2) 0) :=
   fun t ht => by
     rw [hsum u3_ (Or.inr rfl) t ht, hsum u3_ (Or.inr rfl) 0 (by norm_num), h3 t ht]
 have hvb : ∀ k, (vx k = 0 ∧ vy k = 0) ∨ (vx k = 1 ∧ vy k = 0) ∨ (vx k = -1 ∧ vy k = 0) ∨
     (vx k = 0 ∧ vy k = 1) ∨ (vx k = 0 ∧ vy k = -1) := fun k => by
   dsimp only [vx, vy]; split_ifs <;> omega
 have hv0 : (vx (r j1) = 0 ∧ vy (r j1) = 0) ∧ (vx (r j2) = 0 ∧ vy (r j2) = 0) := by
   have b1 := bS 1 (by norm_num); have b2 := bS 2 (by norm_num)
   have b3 := bS 3 (by norm_num); have b4 := bS 4 (by norm_num)
   simp only [cD j1 (r j1) (hr j1) hu0.1 0 (by norm_num),
     cD j1 (r j1) (hr j1) hu0.1 1 (by norm_num), cD j1 (r j1) (hr j1) hu0.1 2 (by norm_num),
     cD j1 (r j1) (hr j1) hu0.1 3 (by norm_num), cD j1 (r j1) (hr j1) hu0.1 4 (by norm_num),
     cD j2 (r j2) (hr j2) hu0.2 0 (by norm_num), cD j2 (r j2) (hr j2) hu0.2 1 (by norm_num),
     cD j2 (r j2) (hr j2) hu0.2 2 (by norm_num), cD j2 (r j2) (hr j2) hu0.2 3 (by norm_num),
     cD j2 (r j2) (hr j2) hu0.2 4 (by norm_num)] at b1 b2 b3 b4
   have d1 := hvb (r j1); have d2 := hvb (r j2)
   set x1 := vx (r j1); set y1 := vy (r j1); set x2 := vx (r j2); set y2 := vy (r j2)
   by_cases h12 : j2 = j1
   · subst h12; simp only [↓reduceIte, add_zero] at b1 b2 b3 b4
     suffices hx0 : x1 = 0 ∧ y1 = 0 from ⟨hx0, hx0⟩
     have i2 := j2.isLt; set v2 := j2.val; clear_value v2 x1 y1
     clear hsum aJ bH hub hu0 cD bS hvb hr h1 h3 heven d1 d2 x2 y2
     interval_cases v2 <;>
       (simp only [reduceMul, Nat.reduceAdd, reduceMod, reduceEqDiff,
       ↓reduceIte] at b1 b2 b3 b4; omega)
   · simp only [if_neg h12] at b1 b2 b3 b4
     have hne : j1.val ≠ j2.val := val_ne_of_ne (Ne.symm h12)
     have i1 := j1.isLt; have i2 := j2.isLt
     set v1 := j1.val; set v2 := j2.val; clear_value v1 v2 x1 y1 x2 y2
     clear hsum aJ bH hub hu0 cD bS hvb hr h1 h3 heven h12
     rcases (⟨by omega,
                  by omega⟩ : (v1 = 0 ∨ v1 = 1 ∨ v1 = 2 ∨ v1 = 3 ∨ v1 = 4) ∧ (v2 = 0 ∨ v2 = 1 ∨
       v2 = 2 ∨ v2 = 3 ∨ v2 = 4)) with ⟨rfl|rfl|rfl|rfl|rfl, rfl|rfl|rfl|rfl|rfl⟩ <;>
       first | exact (hne rfl).elim
             | (simp only [reduceMul, Nat.reduceAdd, reduceMod, reduceEqDiff,
         ↓reduceIte] at b1 b2 b3 b4; omega)
 exact ⟨fun ho => o15f _ (hr j1) ho hu0.1.1 hu0.1.2.1 hu0.1.2.2 hv0.1.1 hv0.1.2,
   fun ho => o15f _ (hr j2) ho hu0.2.1 hu0.2.2.1 hu0.2.2.2 hv0.2.1 hv0.2.2⟩
private lemma hmk5 (r : Fin 5 → ℕ) (a0 a1 a2 a3 a4 : ℕ)
   (e0 : r 0 = a0) (e1 : r 1 = a1) (e2 : r 2 = a2) (e3 : r 3 = a3) (e4 : r 4 = a4) :
   r = ![a0, a1, a2, a3, a4] := by
 funext j; fin_cases j <;> assumption
private def ix10 (i : Fin 10) : TenIdx := (⟨i.val / 2, by have := i.isLt; omega⟩, i.val % 2 = 0)
private def ui10 (x : TenIdx) : Fin 10 :=
 ⟨2 * x.1.val + if x.2 then 0 else 1, by have := x.1.isLt; split_ifs <;> omega⟩
private lemma g8 : (∀ i, ui10 (ix10 i) = i) ∧ (∀ x, ix10 (ui10 x) = x) :=
 ⟨fun i => by fin_cases i <;> rfl,
  fun ⟨j, b⟩ => by fin_cases j <;> cases b <;> rfl⟩
private def G60 (r : Fin 5 → ℕ) : Prop :=
 IsFivePlusFive (fun j => root 60 (r j : ℤ)) ∨
 IsFiveTwoCycles (fun j => root 60 (r j : ℤ)) ∨
 (∃ k : Fin 5, ∃ g ∈ sporadicAsymPos, r = shiftTuple k g ∨ r = fun j => 30 - shiftTuple k g j) ∨
 (∃ k : Fin 5, ∃ g ∈ sporadicThreePos, r = shiftTuple k g ∨ r = fun j => 30 - shiftTuple k g j) ∨
 (∃ k : Fin 5, ∃ g ∈ sporadicThreeZero, r = shiftTuple k g)
private lemma g6c (c : ℕ) : G60 (fun _ => c) := by
 left
 let e : Bool × Fin 5 ≃ TenIdx :=
   { toFun := fun p => (3 * p.2, p.1), invFun := fun x => (x.2, 2 * x.1),
     left_inv := fun ⟨b, k⟩ => by ext <;> [rfl; (fin_cases k <;> rfl)],
     right_inv := fun ⟨j, b⟩ => by ext <;> [(fin_cases j <;> rfl); rfl] }
 have hr5 : ∀ k : Fin 5, root 5 (2 * ((3 * k).val : ℤ)) = root 5 (k.val : ℤ) := fun k => by
   fin_cases k <;> refine (rt_e (by norm_num) _ _).mpr ?_
   · exact ⟨0, by rfl⟩
   · exact ⟨1, by rfl⟩
   · exact ⟨0, by rfl⟩
   · exact ⟨1, by rfl⟩
   · exact ⟨0, by rfl⟩
 exact ⟨root 60 (c : ℤ), (root 60 (c : ℤ))⁻¹, e,
   fun k => by change root 5 (2 * ((3 * k).val : ℤ)) * root 60 (c : ℤ) = _; rw [hr5, mul_comm],
   fun k => by change root 5 (2 * ((3 * k).val : ℤ)) * (root 60 (c : ℤ))⁻¹ = _; rw [hr5, mul_comm]⟩
private def f10L : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
private lemma hC (i : Fin 10) : i ∈ f10L := by fin_cases i <;> simp [f10L]
private lemma g52 (r : Fin 5 → ℕ) (m : Fin 10 → Fin 10)
   (hb : (f10L.all fun i => Nat.ble (r (ix10 i).1) 60 && !(m i == i) && (m (m i) == i) &&
     ((BL r (ix10 (m i)) + 30) % 60 == BL r (ix10 i))) = true := by rfl) :
   G60 r := by
 have h : ∀ i : Fin 10, r (ix10 i).1 ≤ 60 ∧ m i ≠ i ∧ m (m i) = i ∧
     (BL r (ix10 (m i)) + 30) % 60 = BL r (ix10 i) := fun i => by
   have hi := List.all_eq_true.mp hb i (hC i)
   simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
     beq_iff_eq] at hi
   exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩
 have hr : ∀ j, r j ≤ 60 := fun j => by simpa [g8.2 (j, true)] using (h (ui10 (j, true))).1
 right; left
 refine ⟨fun x => ix10 (m (ui10 x)),
   fun x hx => (h (ui10 x)).2.1 (by simpa [g8.1] using congr_arg ui10 hx),
   fun x => by dsimp only; rw [g8.1, (h (ui10 x)).2.2.1, g8.2], fun x => ?_⟩
 rw [hV r hr, hV r hr]; have he := (h (ui10 x)).2.2.2; rw [g8.2] at he
 have h1 : root 60 (BL r x : ℤ) = -root 60 (BL r (ix10 (m (ui10 x))) : ℤ) := by
   rw [← he, show (60 : ℕ) = 2 * 30 from rfl, ← r_ah (by norm_num : 0 < 30)]
   refine (rt_e (by norm_num) _ _).mpr ?_
   set u := BL r (ix10 (m (ui10 x)))
   exact ⟨-((u + 30) / 60 : ℕ), by push_cast; linarith [mod_add_div (u + 30) 60]⟩
 rw [h1, add_neg_cancel]
private lemma g55 (r : Fin 5 → ℕ) (a b : ℕ) (p : Fin 10 → Fin 10)
   (hb : (f10L.all fun i => Nat.ble (r (ix10 i).1) 60 && f10L.any (fun k => p k == i) &&
     (BL r (ix10 (p i)) == if Nat.ble i.val 4 then a + 12 * i.val else b + 12 * (i.val - 5)))
     = true := by rfl) : G60 r := by
 have h : ∀ i : Fin 10, r (ix10 i).1 ≤ 60 ∧ (∃ k : Fin 10, p k = i) ∧
     BL r (ix10 (p i)) = if i.val < 5 then a + 12 * i.val else b + 12 * (i.val - 5) := fun i => by
   have hi := List.all_eq_true.mp hb i (hC i)
   simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, beq_iff_eq] at hi
   refine ⟨hi.1.1, let ⟨k, _, hk⟩ := hi.1.2; ⟨k, hk⟩, ?_⟩
   rw [hi.2]; split_ifs <;> omega
 have hr : ∀ j, r j ≤ 60 := fun j => by simpa [g8.2 (j, true)] using (h (ui10 (j, true))).1
 let ep : Fin 10 ≃ Fin 10 := ofBijective p (Finite.surjective_iff_bijective.mp fun i => (h i).2.1)
 let eb : Bool × Fin 5 ≃ Fin 10 :=
   ⟨fun q => ⟨(if q.1 then 0 else 5) + q.2.val, by have := q.2.isLt; split_ifs <;> omega⟩,
    fun i => (Nat.ble i.val 4, ⟨i.val % 5, by omega⟩),
    fun ⟨s, k⟩ => by cases s <;> fin_cases k <;> rfl, fun i => by fin_cases i <;> rfl⟩
 let eu : Fin 10 ≃ TenIdx := ⟨ix10, ui10, g8.1, g8.2⟩
 have h5 : ∀ k : Fin 5, root 5 (k.val : ℤ) = root 60 (12 * (k.val : ℤ)) :=
   fun k => (rml (by norm_num : 12 ≠ 0) 5 _).symm
 left; refine ⟨root 60 (a : ℤ), root 60 (b : ℤ), (eb.trans ep).trans eu, fun k => ?_, fun k => ?_⟩
 · have hk := k.isLt; let i : Fin 10 := ⟨k.val, by omega⟩
   have hi : ((eb.trans ep).trans eu) (true, k) = ix10 (p i) := by simp [eb, ep, eu, i]
   rw [hi, hV r hr, (h i).2.2, if_pos hk, h5, ← r_ad]; push_cast; rfl
 · have hk := k.isLt; let i : Fin 10 := ⟨5 + k.val, by omega⟩
   have hi : ((eb.trans ep).trans eu) (false, k) = ix10 (p i) := rfl
   rw [hi, hV r hr, (h i).2.2, if_neg (by dsimp [i]; omega), h5, ← r_ad]
   dsimp only [i]; rw [Nat.add_sub_cancel_left]; push_cast; rfl
private lemma g_sh (s : Fin 5) {r : Fin 5 → ℕ} (h : G60 (shiftTuple s r)) :
   G60 r := by
 have aK : ∀ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x = root 5 (2 * (s.val : ℤ)) *
       pentTerm (fun j => root 60 (shiftTuple s r j : ℤ)) (x.1 - s, x.2) := fun ⟨j, b⟩ => by
   have hr5 : root 5 (2 * (j.val : ℤ)) =
       root 5 (2 * (s.val : ℤ)) * root 5 (2 * ((j - s).val : ℤ)) := by
     rw [← r_ad]; refine (rt_e (by norm_num) _ _).mpr ?_
     have := j.isLt; have := s.isLt; rcases le_or_gt s.val j.val with hle|hgt
     · have aB : ((j - s).val : ℤ) = (j.val : ℤ) - (s.val : ℤ) := by rw [val_sub]; omega
       exact ⟨0, by rw [aB]; push_cast; ring1⟩
     · have aB : ((j - s).val : ℤ) = (j.val : ℤ) + 5 - (s.val : ℤ) := by rw [val_sub]; omega
       exact ⟨-2, by rw [aB]; push_cast; ring1⟩
   cases b <;> (simp only [pentTerm, shiftTuple, sub_add_cancel]; rw [hr5, mul_assoc])
 let sh : TenIdx ≃ TenIdx :=
   { toFun := fun x => (x.1 + s, x.2)
     invFun := fun x => (x.1 - s, x.2)
     left_inv := fun ⟨j, b⟩ => by simp
     right_inv := fun ⟨j, b⟩ => by simp }
 rcases h with ⟨w₁, w₂, e, he1, he2⟩ | ⟨τ, hne, aI, aA⟩ |
   ⟨k, g, hg, he | he⟩ | ⟨k, g, hg, he | he⟩ | ⟨k, g, hg, he⟩
 · left; refine ⟨root 5 (2 * (s.val : ℤ)) * w₁, root 5 (2 * (s.val : ℤ)) * w₂,
     e.trans sh, fun i => ?_, fun i => ?_⟩
   · simp only [Equiv.trans_apply, sh, Equiv.coe_fn_mk, aK, add_sub_cancel_right, he1, mul_assoc]
   · simp only [Equiv.trans_apply, sh, Equiv.coe_fn_mk, aK, add_sub_cancel_right, he2, mul_assoc]
 · right; left; refine ⟨fun x => sh (τ (sh.symm x)),
     fun x h => hne (sh.symm x) (sh.injective (by simpa using h)),
     fun x => by simp [aI], fun x => ?_⟩
   simp only [sh, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, aK, add_sub_cancel_right, ← mul_add,
     aA, mul_zero]
 · right; right; left; exact ⟨k - s, g, hg, Or.inl (by
     rw [← k9 r, ← neg_add_cancel s, ← sh_a, he, sh_a]; congr 1; abel)⟩
 · right; right; left; exact ⟨k - s, g, hg, Or.inr
     (by funext j; have h1 := congr_fun he (j -
          s); dsimp only [shiftTuple] at h1 ⊢; rw [sub_add_cancel] at h1; rw [show j + (k - s) =
     j - s + k by abel]; exact h1)⟩
 · right; right; right; left; exact ⟨k - s, g, hg, Or.inl (by
     rw [← k9 r, ← neg_add_cancel s, ← sh_a, he, sh_a]; congr 1; abel)⟩
 · right; right; right; left; exact ⟨k - s, g, hg, Or.inr
     (by funext j; have h1 := congr_fun he (j -
          s); dsimp only [shiftTuple] at h1 ⊢; rw [sub_add_cancel] at h1; rw [show j + (k - s) =
     j - s + k by abel]; exact h1)⟩
 · right; right; right; right; exact ⟨k - s, g, hg, by
     rw [← k9 r, ← neg_add_cancel s, ← sh_a, he, sh_a]; congr 1; abel⟩
private lemma f5 {f g : Fin 5 → ℕ}
   (h0 : f 0 = g 0 := by rfl) (h1 : f 1 = g 1 := by rfl) (h2 : f 2 = g 2 := by rfl)
   (h3 : f 3 = g 3 := by rfl) (h4 : f 4 = g 4 := by rfl) : ∀ j, f j = g j := by
 intro j; fin_cases j <;> assumption
private lemma g_cp {r : Fin 5 → ℕ} (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29)
   (h : G60 (fun j => 30 - r j)) : G60 r := by
 have aK : ∀ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x =
     -pentTerm (fun j => root 60 ((30 - r j : ℕ) : ℤ)) (flip x) := fun ⟨j, b⟩ => by
   have h30 : ∀ k ≤ 30, root 60 ((30 - k : ℕ) : ℤ) = -(root 60 (k : ℤ))⁻¹ := fun k hk => by
     rw [← r_ng, show (60 : ℕ) = 2 * 30 by norm_num, ← r_ah (by norm_num : 0 < 30)]
     exact (rt_e (by norm_num) _ _).mpr ⟨0, by omega⟩
   have h1 := h30 (r j) (by have := (hr j).2; omega)
   have h2 : (root 60 ((30 - r j : ℕ) : ℤ))⁻¹ = -root 60 (r j : ℤ) := by rw [h1, inv_neg, inv_inv]
   cases b
   · simp [pentTerm, flip, h1]
   · simp [pentTerm, flip, h2]
 have hfl : Involutive flip := fl_i
 let fe : TenIdx ≃ TenIdx := ⟨flip, flip, hfl, hfl⟩
 have BI : ∀ (k : Fin 5) (g : Fin 5 → ℕ), (∀ j, g j ≤ 29) →
     ((fun j => 30 - r j) = shiftTuple k g → r = shiftTuple k (fun j => 30 - g j)) ∧
     ((fun j => 30 - r j) = shiftTuple k (fun j => 30 - g j) → r = shiftTuple k g) := by
   intro k g hg; refine ⟨fun he => funext fun j => ?_, fun he => funext fun j => ?_⟩
   · have := congr_fun he j; have := hr j; have := hg (j + k); dsimp [shiftTuple] at *; omega
   · have := congr_fun he j; have := hr j; have := hg (j + k); dsimp [shiftTuple] at *; omega
 have bd : ∀ (g : Fin 5 → ℕ), Nat.ble (g 0) 29 = true → Nat.ble (g 1) 29 = true →
     Nat.ble (g 2) 29 = true → Nat.ble (g 3) 29 = true → Nat.ble (g 4) 29 = true → ∀ j, g j ≤ 29 :=
   fun _ a b c d e j => Nat.le_of_ble_eq_true (by fin_cases j <;> assumption)
 let ok : (Fin 5 → ℕ) → Bool := fun g =>
   Nat.ble (g 0) 29 && Nat.ble (g 1) 29 && Nat.ble (g 2) 29 && Nat.ble (g 3) 29 && Nat.ble (g 4) 29
 have hok : ∀ L : List (Fin 5 → ℕ), L.all ok = true → ∀ g ∈ L, ∀ j, g j ≤ 29 := fun L hL g hg => by
   have h := List.all_eq_true.mp hL g hg; simp only [ok, Bool.and_eq_true] at h
   exact bd g h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
 have hbdA := hok sporadicAsymPos rfl; have hbdT := hok sporadicThreePos rfl
 rcases h with ⟨w₁, w₂, e, he1, he2⟩ | ⟨τ, hne, aI, aA⟩ |
   ⟨k, g, hg, he | he⟩ | ⟨k, g, hg, he | he⟩ | ⟨k, g, hg, he⟩
 · left; refine ⟨-w₁, -w₂, e.trans fe, fun i => by
       change pentTerm _ (flip (e (true, i))) = _; rw [aK, fl_i, he1, neg_mul],
     fun i => by
       change pentTerm _ (flip (e (false, i))) = _; rw [aK, fl_i, he2, neg_mul]⟩
 · right; left; refine ⟨fun x => flip (τ (flip x)),
     fun x hx => hne (flip x) (by simpa [fl_i] using congr_arg flip hx),
     fun x => by simp [fl_i, aI],
     fun x => by simp [aK, fl_i, ← neg_add, aA]⟩
 · right; right; left; exact ⟨k, g, hg, Or.inr ((BI k g (hbdA g hg)).1 he)⟩
 · right; right; left; exact ⟨k, g, hg, Or.inl ((BI k g (hbdA g hg)).2 he)⟩
 · right; right; right; left; exact ⟨k, g, hg, Or.inr ((BI k g (hbdT g hg)).1 he)⟩
 · right; right; right; left; exact ⟨k, g, hg, Or.inl ((BI k g (hbdT g hg)).2 he)⟩
 · right; right; right; right
   have hbdZ : ∀ j, g j ≤ 29 := by
     simp only [sporadicThreeZero, List.mem_cons, not_mem_nil, or_false] at hg
     rcases hg with rfl|rfl|rfl|rfl <;> (intro j; fin_cases j <;> norm_num)
   have eW := (BI k g hbdZ).1 he
   refine ⟨k, fun j => 30 - g j, ?_, eW⟩
   simp only [sporadicThreeZero, List.mem_cons, not_mem_nil, or_false] at hg ⊢
   rcases hg with rfl|rfl|rfl|rfl
   · exact Or.inr (Or.inl (funext fun j => by fin_cases j <;> rfl))
   · exact Or.inl (funext fun j => by fin_cases j <;> rfl)
   · exact Or.inr (Or.inr (Or.inr (funext fun j => by fin_cases j <;> rfl)))
   · exact Or.inr (Or.inr (Or.inl (funext fun j => by fin_cases j <;> rfl)))
private def Sk5 (a b : Fin 5 → ℤ) : Prop :=
 (∀ j, (a j = 0 ∧ b j = 0) ∨ (a j = 1 ∧ b j = 0) ∨ (a j = -1 ∧ b j = 0) ∨
   (a j = 0 ∧ b j = 1) ∨ (a j = 0 ∧ b j = -1)) ∧
 ∀ m : Fin 5, a (m + 4) - a (m + 1) + b (m + 2) - b (m + 3) = 0
private lemma DU {x y : Fin 5 → ℤ} (h : Sk5 x y) (hz : x 4 = 0 ∧ y 4 = 0)
   (hnz : ∀ j : Fin 5, j ≠ 4 → ¬(x j = 0 ∧ y j = 0)) :
   (x 0 = 0 ∧ y 0 = -1 ∧ x 1 = -1 ∧ y 1 = 0 ∧ x 2 = 1 ∧ y 2 = 0 ∧ x 3 = 0 ∧ y 3 = 1) ∨
   (x 0 = 0 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 0 ∧ x 2 = -1 ∧ y 2 = 0 ∧ x 3 = 0 ∧ y 3 = -1) := by
 have m : ∀ j : Fin 5,
   j ≠ 4 → (x j = 1 ∧ y j = 0) ∨ (x j = -1 ∧ y j = 0) ∨ (x j = 0 ∧ y j = 1) ∨ (x j = 0 ∧ y j =
   -1) :=
   fun j hj => by have := h.1 j; have := hnz j hj; omega
 have m0 := m 0 (by simp); have m1 := m 1 (by simp); have m2 := m 2 (by simp); have m3 := m 3
   (by simp)
 have e0 := h.2 0; have e1 := h.2 1; have e2 := h.2 2; have e3 := h.2 3; have e4 := h.2 4
 dsimp only [isValue, reduceAdd] at e0 e1 e2 e3 e4
 rw [hz.1] at e0 e3; rw [hz.2] at e1 e2; clear h hz hnz m
 have : (x 2 ≠ 0 → y 2 = 0) ∧ (x 2 = 0 → y 2 ≠ 0) ∧ -1 ≤ x 2 ∧ x 2 ≤ 1 := by omega
 have : (x 3 ≠ 0 → y 3 = 0) ∧ (x 3 = 0 → y 3 ≠ 0) ∧ -1 ≤ x 3 ∧ x 3 ≤ 1 := by omega
 clear m2 m3
 rcases m0 with ⟨a0,b0⟩|⟨a0,b0⟩|⟨a0,b0⟩|⟨a0,b0⟩ <;>
   rcases m1 with ⟨a1,b1⟩|⟨a1,b1⟩|⟨a1,b1⟩|⟨a1,b1⟩ <;>
   (simp only [a0,b0,a1,b1] at e0 e1 e2 e3 e4; omega)
private abbrev V5 (r : Fin 5 → ℕ) (a b c d e : ℕ) : Prop :=
 r 0 = a ∧ r 1 = b ∧ r 2 = c ∧ r 3 = d ∧ r 4 = e
private lemma v5e {r : Fin 5 → ℕ} {a b c d e : ℕ} (h : V5 r a b c d e) :
   r = ![a, b, c, d, e] := by funext j; fin_cases j <;>
     simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
private lemma CL {r : Fin 5 → ℕ} {a : ℕ} (h : V5 r a a a a a) : G60 r := by
 rw [show r = fun _ => a by funext j; fin_cases j <;>
                             simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]]
 exact g6c a
private lemma gs1 (k : Fin 5) (g : Fin 5 → ℕ) {r : Fin 5 → ℕ}
   (h : (∀ j, r j = shiftTuple k g j) ∨ (∀ j, r j = 30 - shiftTuple k g j))
   (hg : g ∈ sporadicAsymPos := by simp [sporadicAsymPos]) : G60 r :=
 Or.inr (Or.inr (Or.inl ⟨k, g, hg, h.imp funext funext⟩))
private lemma gs2 (k : Fin 5) (g : Fin 5 → ℕ) {r : Fin 5 → ℕ}
   (h : (∀ j, r j = shiftTuple k g j) ∨ (∀ j, r j = 30 - shiftTuple k g j))
   (hg : g ∈ sporadicThreePos := by simp [sporadicThreePos]) : G60 r :=
 Or.inr (Or.inr (Or.inr (Or.inl ⟨k, g, hg, h.imp funext funext⟩)))
private lemma gs3 (k : Fin 5) (g : Fin 5 → ℕ) {r : Fin 5 → ℕ}
   (h : ∀ j, r j = shiftTuple k g j)
   (hg : g ∈ sporadicThreeZero := by simp [sporadicThreeZero]) : G60 r :=
 Or.inr (Or.inr (Or.inr (Or.inr ⟨k, g, hg, funext h⟩)))
private lemma fin5_skew_classify {a b : Fin 5 → ℤ} (h : Sk5 a b) :
   (∀ j, a j = a 0 ∧ b j = b 0) ∨
   (∃ (k : Fin 5) (s : ℤ), (s = 1 ∨ s = -1) ∧
     ((∀ j, a (j + k) = s * (![0,-1,1,0,0] : Fin 5 → ℤ) j ∧
            b (j + k) = s * (![-1,0,0,1,0] : Fin 5 → ℤ) j) ∨
      (∀ j, a (j + k) = s * (![0,-1,0,0,-1] : Fin 5 → ℤ) j ∧
            b (j + k) = s * (![-1,0,0,0,0] : Fin 5 → ℤ) j) ∨
      (∀ j, a (j + k) = s * (![0,0,0,1,0] : Fin 5 → ℤ) j ∧
            b (j + k) = s * (![-1,-1,0,0,0] : Fin 5 → ℤ) j))) := by
 have hsh : ∀ (k : Fin 5) {x y : Fin 5 → ℤ}, Sk5 x y →
     Sk5 (fun j => x (j + k)) (fun j => y (j + k)) := fun k {_ _} ⟨hd, he⟩ =>
   ⟨fun j => hd (j + k), fun m => by
     simpa only [show ∀ c : Fin 5, m + c + k = m + k + c from fun c => by abel] using he (m + k)⟩
 by_cases hc : ∀ j, a j = a 0 ∧ b j = b 0; · exact Or.inl hc
 right
 have hex0 : ∃ k : Fin 5, a k = 0 ∧ b k = 0 := by
   by_contra hno; rw [not_exists] at hno
   have hs : ∀ j, a j + b j = 1 ∨ a j + b j = -1 := fun j => by
     have := h.1 j; have := hno j; omega
   have aD : ∀ m : Fin 5, a (m + 1) % 2 = a (m + 2) % 2 := fun m => by
     have e1 := h.2 (m + 1); have e2 := h.2 (m + 2); have s1 := hs m; have s2 := hs (m + 3)
     clear hs hno hc hsh
     fin_cases m <;>
       (simp only [zero_eta, mk_one, reduceFinMk, isValue, reduceAdd,
       zero_add] at e1 e2 s1 s2 ⊢; omega)
   have hp : ∀ j, a j % 2 = a 0 % 2 := fun j => by
     clear hs hno hc hsh; have p0 := aD 0; have p1 := aD 1; have p2 := aD 2; have p3 := aD 3
     have p4 := aD 4
     simp only [isValue, reduceAdd, zero_add] at p0 p1 p2 p3 p4
     rcases (by fin_cases j <;>
                 simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;> omega
   apply hc
   by_cases ha0 : a 0 = 0
   · have ha : ∀ j, a j = 0 := fun j => by have p := hp j; rw [ha0] at p; have := h.1 j; omega
     have hb : ∀ m : Fin 5, b (m + 2) = b (m + 3) := fun m => by
       have := h.2 m; rw [ha (m + 4), ha (m + 1)] at this; omega
     have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
     simp only [isValue, reduceAdd, zero_add] at b0 b1 b2 b3
     intro j; refine ⟨(ha j).trans ha0.symm, ?_⟩; rcases
       (by fin_cases j <;>
            simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;> omega
   · have hb : ∀ j, b j = 0 := fun j => by
       have p := hp j; have d := h.1 j; have d0 := h.1 0; clear aD hp hs hno hc hsh; omega
     have ha : ∀ m : Fin 5, a (m + 4) = a (m + 1) := fun m => by
       have := h.2 m; rw [hb (m + 2), hb (m + 3)] at this; omega
     have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
     simp only [isValue, reduceAdd, zero_add] at a0 a1 a2 a3
     intro j; refine ⟨?_, (hb j).trans (hb 0).symm⟩; rcases
       (by fin_cases j <;>
            simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;> omega
 have hfa : ∀ P : Fin 5 → Prop, (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
   fun P => ⟨fun f => ⟨f 0, f 1, f 2, f 3, f 4⟩,
     fun f j => by fin_cases j <;>
       [exact f.1; exact f.2.1; exact f.2.2.1; exact f.2.2.2.1; exact f.2.2.2.2]⟩
 have h1z : ∀ {x y : Fin 5 → ℤ}, Sk5 x y → x 4 = 0 ∧ y 4 = 0 →
     (∀ j : Fin 5, j ≠ 4 → ¬(x j = 0 ∧ y j = 0)) →
     ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j,
       x j = s * (![0,-1,1,0,0] : Fin 5 → ℤ) j ∧ y j = s * (![-1, 0, 0, 1,
         0] : Fin 5 → ℤ) j := by
   intro x y hxy hz hnz
   have zx := hz.1; have zy := hz.2; have q := DU hxy hz hnz; rcases q with q|q
   · exact ⟨1, Or.inl rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
   · exact ⟨-1, Or.inr rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
 have h2a : ∀ {x y : Fin 5 → ℤ}, Sk5 x y → x 2 = 0 ∧ y 2 = 0 → x 3 = 0 ∧ y 3 = 0 →
     ¬(x 0 = 0 ∧ y 0 = 0 ∧ x 1 = 0 ∧ y 1 = 0 ∧ x 4 = 0 ∧ y 4 = 0) →
     ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j,
       x j = s * (![0,-1,0,0,-1] : Fin 5 → ℤ) j ∧ y j = s * (![-1, 0, 0, 0,
         0] : Fin 5 → ℤ) j := by
   intro x y ⟨hd, he⟩ ⟨z2x, z2y⟩ ⟨z3x, z3y⟩ hnz
   have d0 := hd 0; have d1 := hd 1; have d4 := hd 4
   have e0 := he 0; have e1 := he 1; have e2 := he 2; have e3 := he 3; have e4 := he 4
   simp only [isValue, reduceAdd, zero_add] at e0 e1 e2 e3 e4
   have q : (x 0 = 0 ∧ y 0 = -1 ∧ x 1 = -1 ∧ y 1 = 0 ∧ x 4 = -1 ∧ y 4 = 0) ∨
       (x 0 = 0 ∧ y 0 = 1 ∧ x 1 = 1 ∧ y 1 = 0 ∧ x 4 = 1 ∧ y 4 = 0) := by
     clear hd he hsh hc hfa h1z
     rcases d0 with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
       rcases d1 with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
   rcases q with q|q
   · exact ⟨1, Or.inl rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
   · exact ⟨-1, Or.inr rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
 have h2n : ∀ {x y : Fin 5 → ℤ}, Sk5 x y → x 2 = 0 ∧ y 2 = 0 → x 4 = 0 ∧ y 4 = 0 →
     ¬(x 0 = 0 ∧ y 0 = 0 ∧ x 1 = 0 ∧ y 1 = 0 ∧ x 3 = 0 ∧ y 3 = 0) →
     ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ j,
       x j = s * (![0,0,0,1,0] : Fin 5 → ℤ) j ∧ y j = s * (![-1, -1, 0, 0,
         0] : Fin 5 → ℤ) j := by
   intro x y ⟨hd, he⟩ ⟨z2x, z2y⟩ ⟨z4x, z4y⟩ hnz
   have d0 := hd 0; have d1 := hd 1; have d3 := hd 3
   have e0 := he 0; have e1 := he 1; have e2 := he 2; have e3 := he 3; have e4 := he 4
   simp only [isValue, reduceAdd, zero_add] at e0 e1 e2 e3 e4
   have q : (x 0 = 0 ∧ y 0 = -1 ∧ x 1 = 0 ∧ y 1 = -1 ∧ x 3 = 1 ∧ y 3 = 0) ∨
       (x 0 = 0 ∧ y 0 = 1 ∧ x 1 = 0 ∧ y 1 = 1 ∧ x 3 = -1 ∧ y 3 = 0) := by
     clear hd he hsh hc hfa h1z h2a
     rcases d0 with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
       rcases d1 with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
   rcases q with q|q
   · exact ⟨1, Or.inl rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
   · exact ⟨-1, Or.inr rfl, by
       simp only [hfa, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega⟩
 have eY : ∀ k : Fin 5, ¬(a (0 + k) = 0 ∧ b (0 + k) = 0 ∧ a (1 + k) = 0 ∧ b (1 + k) = 0 ∧
     a (2 + k) = 0 ∧ b (2 + k) = 0 ∧ a (3 + k) = 0 ∧ b (3 + k) = 0 ∧ a (4 + k) = 0 ∧ b (4 + k) =
       0) :=
   fun k ⟨u0,v0,u1,v1,u2,v2,u3,v3,u4,v4⟩ => hc fun j => by
     have hz : ∀ i : Fin 5, a (i + k) = 0 ∧ b (i + k) = 0 := fun i => by
       rcases (by fin_cases i <;>
                   simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl|rfl <;>
         exact ⟨by assumption, by assumption⟩
     have hj := hz (j - k); have h0 := hz (-k); rw [sub_add_cancel] at hj
     rw [neg_add_cancel] at h0
     exact ⟨hj.1.trans h0.1.symm, hj.2.trans h0.2.symm⟩
 rcases hex0 with ⟨k0, hk₀⟩
 by_cases h2 : ∃ i : Fin 5, i ≠ 4 ∧ a (i + (k0 - 4)) = 0 ∧ b (i + (k0 - 4)) = 0
 · rcases h2 with ⟨i, hi4, hi⟩
   have hk4 : a (4 + (k0 - 4)) = 0 ∧ b (4 + (k0 - 4)) = 0 := by simpa using hk₀
   have fV : ∀ c d : Fin 5, c + (d + (k0 - 4)) = (c + d) + (k0 - 4) := fun c d => by abel
   rcases (by fin_cases i <;>
               simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl|rfl
   · have z2 : a (2 + (2 + (k0 - 4))) = 0 ∧ b (2 + (2 + (k0 - 4))) = 0 := by rwa [fV]
     have z3 : a (3 + (2 + (k0 - 4))) = 0 ∧ b (3 + (2 + (k0 - 4))) = 0 := by rwa [fV]
     rcases h2a (hsh (2 + (k0 - 4)) h) z2 z3 (fun ⟨a0,b0,a1,b1,a4,b4⟩ =>
       eY _ ⟨a0,b0,a1,b1,z2.1,z2.2,z3.1,z3.2,a4,b4⟩) with ⟨s, hs, hq⟩
     exact ⟨2 + (k0 - 4), s, hs, Or.inr (Or.inl hq)⟩
   · have z2 : a (2 + (2 + (k0 - 4))) = 0 ∧ b (2 + (2 + (k0 - 4))) = 0 := by rwa [fV]
     have z4 : a (4 + (2 + (k0 - 4))) = 0 ∧ b (4 + (2 + (k0 - 4))) = 0 := by rwa [fV]
     rcases h2n (hsh (2 + (k0 - 4)) h) z2 z4 (fun ⟨a0,b0,a1,b1,a3,b3⟩ =>
       eY _ ⟨a0,b0,a1,b1,z2.1,z2.2,a3,b3,z4.1,z4.2⟩) with ⟨s, hs, hq⟩
     exact ⟨2 + (k0 - 4), s, hs, Or.inr (Or.inr hq)⟩
   · rcases h2n (hsh (k0 - 4) h) hi hk4 (fun ⟨a0,b0,a1,b1,a3,b3⟩ =>
       eY _ ⟨a0,b0,a1,b1,hi.1,hi.2,a3,b3,hk4.1,hk4.2⟩) with ⟨s, hs, hq⟩
     exact ⟨k0 - 4, s, hs, Or.inr (Or.inr hq)⟩
   · have z2 : a (2 + (1 + (k0 - 4))) = 0 ∧ b (2 + (1 + (k0 - 4))) = 0 := by rwa [fV]
     have z3 : a (3 + (1 + (k0 - 4))) = 0 ∧ b (3 + (1 + (k0 - 4))) = 0 := by rwa [fV]
     rcases h2a (hsh (1 + (k0 - 4)) h) z2 z3 (fun ⟨a0,b0,a1,b1,a4,b4⟩ =>
       eY _ ⟨a0,b0,a1,b1,z2.1,z2.2,z3.1,z3.2,a4,b4⟩) with ⟨s, hs, hq⟩
     exact ⟨1 + (k0 - 4), s, hs, Or.inr (Or.inl hq)⟩
   · exact (hi4 rfl).elim
 · rcases h1z (hsh (k0 - 4) h) (by simpa using hk₀)
     (fun j hj q => h2 ⟨j, hj, q⟩) with ⟨s, hs, hq⟩
   exact ⟨k0 - 4, s, hs, Or.inl hq⟩
private lemma oM3 {r : Fin 5 → ℕ}
   (hr : ∀ j, r j = 3 ∨ r j = 9 ∨ r j = 15 ∨ r j = 21 ∨ r j = 27)
   (d6 : ∀ t < 5, (∑ j : Fin 5, (jT_ u1_ j (r j) t + 2 * jT_ u3_ j (r j) t)) =
     ∑ j : Fin 5, (jT_ u1_ j (r j) 0 + 2 * jT_ u3_ j (r j) 0)) :
   (∀ j, r j = r 0) ∨
   (∃ k : Fin 5, (∀ j, r (j + k) = (![3,9,21,27,15] : Fin 5 → ℕ) j) ∨
     (∀ j, r (j + k) = (![27,21,9,3,15] : Fin 5 → ℕ) j)) ∨
   (∃ k : Fin 5, (∀ j, r (j + k) = (![3,9,15,15,9] : Fin 5 → ℕ) j) ∨
     (∀ j, r (j + k) = (![27,21,15,15,21] : Fin 5 → ℕ) j) ∨
     (∀ j, r (j + k) = (![3,3,15,21,15] : Fin 5 → ℕ) j) ∨
     (∀ j, r (j + k) = (![27,27,15,9,15] : Fin 5 → ℕ) j)) := by
 let a : Fin 5 → ℤ := fun j => if r j = 21 then 1 else if r j = 9 then -1 else 0
 let b : Fin 5 → ℤ := fun j => if r j = 27 then 1 else if r j = 3 then -1 else 0
 have dM : ∀ j k, (r j = 3 ∨ r j = 9 ∨ r j = 15 ∨ r j = 21 ∨ r j = 27) →
     (k = 3 ∨ k = 9 ∨ k = 15 ∨ k = 21 ∨ k = 27) →
     a j = (if k = 21 then 1 else if k = 9 then -1 else 0) →
     b j = (if k = 27 then 1 else if k = 3 then -1 else 0) → r j = k := by
   intro j k h1 h2; dsimp only [a, b]; omega
 have dC : ∀ (m : Fin 5), (∑ j : Fin 5, (jT_ u1_ j (r j) ((2 * m.val) % 5) +
     2 * jT_ u3_ j (r j) ((2 * m.val) % 5))) =
     2 * (a (m + 4) - a (m + 1) + b (m + 2) - b (m + 3)) := fun m => by
   have hpt : ∀ j : Fin 5, jT_ u1_ j (r j) ((2 * m.val) % 5) +
       2 * jT_ u3_ j (r j) ((2 * m.val) % 5) =
       2 * (a j * ((if (2 * m.val) % 5 = (2 * j.val + 2) % 5 then 1 else 0) -
                   (if (2 * m.val) % 5 = (2 * j.val + 3) % 5 then 1 else 0)) +
            b j * ((if (2 * m.val) % 5 = (2 * j.val + 1) % 5 then 1 else 0) -
                   (if (2 * m.val) % 5 = (2 * j.val + 4) % 5 then 1 else 0))) := fun j => by
     have hj := hr j; dsimp only [a, b, jT_, u1_, u3_]
     set t := (2 * m.val) % 5; set c := 2 * j.val; clear_value t c; clear dM hr d6 m
     have hm : ∀ u, (c + u) % 5 = (c + u % 5) % 5 := fun _ => by omega
     rcases hj with h|h|h|h|h
     all_goals rw [h, hm (3 * _), hm (3 * _)]
     all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self, add_zero,
       (itn t).1, (itn t).2.1, (itn t).2.2.1, (itn t).2.2.2]
     all_goals ring1
   simp_rw [hpt, sum_univ_five]
   rcases (by fin_cases m <;>
               simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (dsimp only [isValue, reduceAdd]; norm_num [ext_iff]; first | rfl|ring1)
 have hsk : Sk5 a b := by
   refine ⟨fun j => by have := hr j; dsimp only [a, b]; omega, fun m => ?_⟩
   have f0 := (dC 0).symm; have f1 := (dC 1).symm.trans (d6 _ (by omega))
   have f2 := (dC 2).symm.trans (d6 _ (by omega)); have f3 := (dC 3).symm.trans (d6 _ (by omega))
   have f4 := (dC 4).symm.trans (d6 _ (by omega))
   simp only [isValue, reduceAdd, zero_add] at f0 f1 f2 f3 f4
   have f0' : a 4 - a 1 + b 2 - b 3 = a 4 - a 1 + b 2 - b 3 := rfl
   have e1 := f1.trans f0.symm; have e2 := f2.trans f0.symm; have e3 := f3.trans f0.symm
   have e4 := f4.trans f0.symm
   clear f0 f1 f2 f3 f4 dC dM hr d6
   rcases (by fin_cases m <;>
               simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (dsimp only [isValue, reduceAdd]; omega)
 rcases fin5_skew_classify hsk with hc|⟨k, s, hs, hq|hq|hq⟩
 · exact Or.inl fun j => dM j (r 0) (hr j) (hr 0) (hc j).1 (hc j).2
 all_goals rcases hs with hs|hs
 · exact Or.inr (Or.inl ⟨k, Or.inl fun j => dM (j + k) _ (hr _) (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this)⟩)
 · exact Or.inr (Or.inl ⟨k, Or.inr fun j => dM (j + k) _ (hr _) (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this)⟩)
 · exact Or.inr (Or.inr ⟨k, Or.inl fun j => dM (j + k) _ (hr _) (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this)⟩)
 · exact Or.inr (Or.inr ⟨k, Or.inr (Or.inl fun j => dM (j + k) _ (hr _) (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this))⟩)
 · exact Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inl fun j => dM (j + k) _ (hr _)
     (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this)))⟩)
 · exact Or.inr (Or.inr ⟨k, Or.inr (Or.inr (Or.inr fun j => dM (j + k) _ (hr _)
     (by fin_cases j <;> simp)
     (by subst hs; have := (hq j).1; fin_cases j <;> simpa using this)
     (by subst hs; have := (hq j).2; fin_cases j <;> simpa using this)))⟩)
private lemma eu0s {r : Fin 5 → ℕ}
   (hr : ∀ j, r j = 15 ∨ (1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 0)) (m : Fin 5) :
   (∑ j : Fin 5, jT_ u0_ j (r j) ((2 * m.val) % 5)) =
     (if r m = 10 then 1 else if r m = 20 then -1 else 0) +
     (if r (m + 1) = 24 ∨ r (m + 1) = 26 then 1 else if r (m + 1) = 4 ∨ r (m + 1) =
       6 then -1 else 0) +
     (if r (m + 2) = 2 ∨ r (m + 2) = 12 then 1 else if r (m + 2) = 18 ∨ r (m + 2) =
       28 then -1 else 0) +
     (if r (m + 3) = 12 ∨ r (m + 3) = 22 then 1 else if r (m + 3) = 8 ∨ r (m + 3) =
       18 then -1 else 0) +
     (if r (m + 4) = 14 ∨ r (m + 4) = 24 then 1 else if r (m + 4) = 6 ∨ r (m + 4) =
       16 then -1 else 0) := by
 have hpt : ∀ j : Fin 5, jT_ u0_ j (r j) ((2 * m.val) % 5) =
     (if (2 * m.val) % 5 = (2 * j.val) % 5 then (if r j = 10 then 1 else if r j =
       20 then -1 else 0) else 0) +
     (if (2 * m.val) % 5 = (2 * j.val + 3) % 5 then (if r j = 24 ∨ r j = 26 then 1 else if r j =
       4 ∨ r j = 6 then -1 else 0) else 0) +
     (if (2 * m.val) % 5 = (2 * j.val + 1) % 5 then (if r j = 2 ∨ r j = 12 then 1 else if r j =
       18 ∨ r j = 28 then -1 else 0) else 0) +
     (if (2 * m.val) % 5 = (2 * j.val + 4) % 5 then (if r j = 12 ∨ r j = 22 then 1 else if r j =
       8 ∨ r j = 18 then -1 else 0) else 0) +
     (if (2 * m.val) % 5 = (2 * j.val + 2) % 5 then (if r j = 14 ∨ r j = 24 then 1 else if r j =
       6 ∨ r j = 16 then -1 else 0) else 0) := fun j => by
   have jV : r j = 15 ∨ r j = 2 ∨ r j = 4 ∨ r j = 6 ∨ r j = 8 ∨ r j = 10 ∨ r j = 12 ∨ r j = 14 ∨
       r j = 16 ∨ r j = 18 ∨ r j = 20 ∨ r j = 22 ∨ r j = 24 ∨ r j = 26 ∨ r j = 28 := by
     have := hr j; omega
   dsimp only [jT_, u0_]; set t := (2 * m.val) % 5; set a := 2 * j.val; clear_value t a; clear hr m
   have hm : ∀ c, (a + c) % 5 = (a + c % 5) % 5 := fun _ => by omega
   have d : a%5 ≠ (a+1)%5 ∧ a%5 ≠ (a+2)%5 ∧ a%5 ≠ (a+3)%5 ∧ a%5 ≠ (a+4)%5 ∧
     (a+1)%5 ≠ (a+2)%5 ∧ (a+1)%5 ≠ (a+3)%5 ∧ (a+1)%5 ≠ (a+4)%5 ∧
     (a+2)%5 ≠ (a+3)%5 ∧ (a+2)%5 ≠ (a+4)%5 ∧ (a+3)%5 ≠ (a+4)%5 := by omega
   rcases jV with e|h14
   · rw [e]; norm_num
   rcases h14 with e|e|e|e|e|e|e|e|e|e|e|e|e|e
   all_goals rw [e, hm (3 * _), hm (3 * _)]
   all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self, add_zero,
     (itn t).1, (itn t).2.1, (itn t).2.2.1, (itn t).2.2.2]
   all_goals ring1
 simp_rw [hpt, sum_univ_five]
 rcases (by fin_cases m <;>
             simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
   (simp only [isValue, reduceAdd, val_zero, val_one, val_two,
     show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
     reduceMul, Nat.reduceAdd, reduceMod, reduceEqDiff, ↓reduceIte]; ring1)
private def ez6 (u : ℕ) : ℤ := if u = 10 then 1 else if u = 20 then -1 else 0
private def ex6 (u : ℕ) : ℤ := if u = 12 then 1 else if u = 18 then -1 else 0
private def ey6 (u : ℕ) : ℤ := if u = 24 then 1 else if u = 6 then -1 else 0
private def ew0 (k : ℕ) : ℤ := if k == 10 then 1 else if k == 20 then -1 else 0
private def ew1 (k : ℕ) : ℤ :=
   if (k == 24) || (k == 26) then 1 else if (k == 4) || (k == 6) then -1 else 0
private def ew2 (k : ℕ) : ℤ :=
   if (k == 2) || (k == 12) then 1 else if (k == 18) || (k == 28) then -1 else 0
private def ew3 (k : ℕ) : ℤ :=
   if (k == 12) || (k == 22) then 1 else if (k == 8) || (k == 18) then -1 else 0
private def ew4 (k : ℕ) : ℤ :=
   if (k == 14) || (k == 24) then 1 else if (k == 6) || (k == 16) then -1 else 0
private def ewB (a b c d e : ℕ) : Bool :=
 let s := ew0 a + ew1 b + ew2 c + ew3 d + ew4 e
 (ew0 b + ew1 c + ew2 d + ew3 e + ew4 a == s) && (ew0 c + ew1 d + ew2 e + ew3 a + ew4 b == s) &&
 (ew0 d + ew1 e + ew2 a + ew3 b + ew4 c == s) && (ew0 e + ew1 a + ew2 b + ew3 c + ew4 d == s)
private lemma f7 {a b c d e : ℕ}
   (h1 : ew0 b + ew1 c + ew2 d + ew3 e + ew4 a = ew0 a + ew1 b + ew2 c + ew3 d + ew4 e)
   (h2 : ew0 c + ew1 d + ew2 e + ew3 a + ew4 b = ew0 a + ew1 b + ew2 c + ew3 d + ew4 e)
   (h3 : ew0 d + ew1 e + ew2 a + ew3 b + ew4 c = ew0 a + ew1 b + ew2 c + ew3 d + ew4 e)
   (h4 : ew0 e + ew1 a + ew2 b + ew3 c + ew4 d = ew0 a + ew1 b + ew2 c + ew3 d + ew4 e) :
   ewB a b c d e = true := by simp [ewB, h1, h2, h3, h4]
private def v5B (r0 r1 r2 r3 r4 a b c d e : ℕ) : Bool :=
 (r0 == a) && (r1 == b) && (r2 == c) && (r3 == d) && (r4 == e)
private lemma n8 {r : Fin 5 → ℕ} {a b c d e : ℕ} :
   v5B (r 0) (r 1) (r 2) (r 3) (r 4) a b c d e = true ↔ V5 r a b c d e := by
 simp [v5B, V5, and_assoc]
private lemma lm5 {L0 L1 L2 L3 L4 : List ℕ} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
   (h : L0.all (fun a => L1.all (fun b => L2.all (fun c => L3.all (fun d =>
     L4.all (P a b c d))))) = true)
   {a b c d e : ℕ} (h0 : a ∈ L0) (h1 : b ∈ L1) (h2 : c ∈ L2) (h3 : d ∈ L3) (h4 : e ∈ L4) : P a b c
     d e = true :=
 List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
   (List.all_eq_true.mp (List.all_eq_true.mp h _ h0) _ h1) _ h2) _ h3) _ h4
private lemma m6L {u : ℕ} (h : u = 6 ∨ u = 10 ∨ u = 12 ∨ u = 15 ∨ u = 18 ∨ u = 20 ∨ u =
   24) (hn : u ≠ 15) :
   u ∈ ([6, 10, 12, 18, 20, 24] : List ℕ) := by rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp at hn ⊢
private lemma m7L {u : ℕ} (h : u = 6 ∨ u = 10 ∨ u = 12 ∨ u = 15 ∨ u = 18 ∨ u = 20 ∨ u = 24) :
   u ∈ ([6, 10, 12, 15, 18, 20, 24] : List ℕ) := by rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp
private lemma m2L {u a b : ℕ} (h : u = a ∨ u = b) : u ∈ ([a,
   b] : List ℕ) := by rcases h with rfl|rfl <;> simp
private lemma EA : ∀ (r' : Fin 5 → ℕ),
   (∀ j, r' j = 6 ∨ r' j = 10 ∨ r' j = 12 ∨ r' j = 15 ∨ r' j = 18 ∨ r' j = 20 ∨ r' j = 24) →
   (∀ m : Fin 5,
     ez6 (r' m) + ex6 (r' (m + 2)) + ex6 (r' (m + 3)) + ey6 (r' (m + 1)) + ey6 (r' (m + 4)) =
      ez6 (r' 0) + ex6 (r' 2) + ex6 (r' 3) + ey6 (r' 1) + ey6 (r' 4)) →
   ((r' 2 = 15 ∧ r' 3 = 15 ∧ r' 0≠15 ∧ r' 1≠15 ∧ r' 4 ≠ 15) ∨
    (r' 2 = 15 ∧ r' 4 = 15 ∧ r' 0≠15 ∧ r' 1≠15 ∧ r' 3 ≠ 15) ∨
    (r' 4 = 15 ∧ r' 0≠15 ∧ r' 1≠15 ∧ r' 2≠15 ∧ r' 3 ≠ 15) ∨
    ((r' 0 = 10 ∨ r' 0 = 20) ∧ (r' 2 = 10 ∨ r' 2 = 20) ∧
     r' 1≠10 ∧ r' 1≠20 ∧ r' 1≠15 ∧ r' 3≠10 ∧ r' 3≠20 ∧ r' 3≠15 ∧ r' 4≠10 ∧ r' 4≠20 ∧ r' 4 ≠ 15) ∨
    ((r' 0 = 10 ∨ r' 0 = 20) ∧ (r' 1 = 10 ∨ r' 1 = 20) ∧
     r' 2≠10 ∧ r' 2≠20 ∧ r' 2≠15 ∧ r' 3≠10 ∧ r' 3≠20 ∧ r' 3≠15 ∧ r' 4≠10 ∧ r' 4≠20 ∧ r' 4 ≠ 15)) →
   G60 r' := by
 intro r' hZ' he' hcs
 have g1 := he' 1; have g2 := he' 2; have g3 := he' 3; have g4 := he' 4
 dsimp only [isValue, reduceAdd] at g1 g2 g3 g4; clear he'
 have hew : ewB (r' 0) (r' 1) (r' 2) (r' 3) (r' 4) = true := by
   have c0 : ∀ j, ew0 (r' j) = ez6 (r' j) :=
     fun j => by rcases hZ' j with e|e|e|e|e|e|e <;> simp [e, ew0, ez6]
   have c1 : ∀ j, ew1 (r' j) = ey6 (r' j) :=
     fun j => by rcases hZ' j with e|e|e|e|e|e|e <;> simp [e, ew1, ey6]
   have c2 : ∀ j, ew2 (r' j) = ex6 (r' j) :=
     fun j => by rcases hZ' j with e|e|e|e|e|e|e <;> simp [e, ew2, ex6]
   have c3 : ∀ j, ew3 (r' j) = ex6 (r' j) :=
     fun j => by rcases hZ' j with e|e|e|e|e|e|e <;> simp [e, ew3, ex6]
   have c4 : ∀ j, ew4 (r' j) = ey6 (r' j) :=
     fun j => by rcases hZ' j with e|e|e|e|e|e|e <;> simp [e, ew4, ey6]
   refine f7 ?_ ?_ ?_ ?_ <;> (simp_rw [c0, c1, c2, c3, c4]; omega)
 clear g1 g2 g3 g4; have m1 : ∀ {u : ℕ}, u = 15 → u ∈ ([15] : List ℕ) := by rintro _ rfl; simp
 have m4 : ∀ {u : ℕ}, (u = 6 ∨ u = 10 ∨ u = 12 ∨ u = 15 ∨ u = 18 ∨ u = 20 ∨ u = 24) →
     u ≠ 10 → u ≠ 20 → u ≠ 15 → u ∈ ([6, 12, 18, 24] : List ℕ) := by
   rintro u (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp
 rcases hcs with ⟨z2,z3,n0,n1,n4⟩|⟨z2,z4,n0,n1,n3⟩|⟨z4,n0,n1,n2,n3⟩ |
   ⟨q0,q2,a1,b1,c1,a3,b3,c3,a4,b4,c4⟩ | ⟨q0,q1,a2,b2,c2,a3,b3,c3,a4,b4,c4⟩
 · have ht := lm5 (L0 := [6,10,12,18,20,24]) (L1 := [6,10,12,18,20,24]) (L2 := [15]) (L3 :=
     [15]) (L4 := [6,10,12,18,20,24])
     (P := fun a b c d e => !(ewB a b c d e) || v5B a b c d e 6 10 15 15 10 ||
       v5B a b c d e 10 12 15 15 12 || v5B a b c d e 20 18 15 15 18 ||
         v5B a b c d e 24 20 15 15 20)
     rfl (m6L (hZ' 0) n0) (m6L (hZ' 1) n1) (m1 z2) (m1 z3) (m6L (hZ' 4) n4)
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 6 10 15 15 10 ∨ V5 r' 10 12 15 15 12 ∨ V5 r' 20 18 15 15 18 ∨
       V5 r' 24 20 15 15 20) with s|s|s|s
   · exact v5e s ▸ gs2 0 ![6,10,15,15,10] (Or.inl f5)
   · exact v5e s ▸ gs1 0 ![10,12,15,15,12] (Or.inl f5)
   · exact v5e s ▸ gs1 0 ![10,12,15,15,12] (Or.inr f5)
   · exact v5e s ▸ gs2 0 ![6,10,15,15,10] (Or.inr f5)
 · have ht := lm5 (L0 := [6,10,12,18,20,24]) (L1 := [6,10,12,18,20,24]) (L2 := [15]) (L3 :=
     [6,10,12,18,20,24]) (L4 := [15])
     (P := fun a b c d e => !(ewB a b c d e) || v5B a b c d e 6 6 15 20 15 ||
       v5B a b c d e 10 10 15 18 15 || v5B a b c d e 20 20 15 12 15 ||
         v5B a b c d e 24 24 15 10 15)
     rfl (m6L (hZ' 0) n0) (m6L (hZ' 1) n1) (m1 z2) (m6L (hZ' 3) n3) (m1 z4)
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 6 6 15 20 15 ∨ V5 r' 10 10 15 18 15 ∨ V5 r' 20 20 15 12 15 ∨
       V5 r' 24 24 15 10 15) with s|s|s|s
   · exact v5e s ▸ gs1 0 ![6,6,15,20,15] (Or.inl f5)
   · exact v5e s ▸ gs2 0 ![10,10,15,18,15] (Or.inl f5)
   · exact v5e s ▸ gs2 0 ![10,10,15,18,15] (Or.inr f5)
   · exact v5e s ▸ gs1 0 ![6,6,15,20,15] (Or.inr f5)
 · have ht := lm5 (L0 := [6,10,12,18,20,24]) (L1 := [6,10,12,18,20,24]) (L2 :=
     [6,10,12,18,20,24]) (L3 := [6,10,12,18,20,24]) (L4 := [15])
     (P := fun a b c d e => !(ewB a b c d e) || v5B a b c d e 6 10 20 24 15 ||
       v5B a b c d e 10 12 18 20 15 || v5B a b c d e 12 6 6 12 15 ||
       v5B a b c d e 18 24 24 18 15 || v5B a b c d e 20 18 12 10 15 || v5B a b c d e 24 20 10 6 15)
     rfl (m6L (hZ' 0) n0) (m6L (hZ' 1) n1) (m6L (hZ' 2) n2) (m6L (hZ' 3) n3) (m1 z4)
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 6 10 20 24 15 ∨ V5 r' 10 12 18 20 15 ∨ V5 r' 12 6 6 12 15 ∨
     V5 r' 18 24 24 18 15 ∨ V5 r' 20 18 12 10 15 ∨ V5 r' 24 20 10 6 15) with s|s|s|s|s|s
   · exact v5e s ▸ gs3 0 ![6,10,20,24,15] f5
   · exact v5e s ▸ gs3 0 ![10,12,18,20,15] f5
   · exact v5e s ▸ g52 ![12,6,6,12,15] ![5,3,7,1,6,0,4,2,9,8]
   · exact v5e s ▸ g52 ![18,24,24,18,15] ![2,4,0,6,1,7,3,5,9,8]
   · exact v5e s ▸ gs3 0 ![20,18,12,10,15] f5
   · exact v5e s ▸ gs3 0 ![24,20,10,6,15] f5
 · have ht := lm5 (L0 := [10,20]) (L1 := [6,12,18,24]) (L2 := [10,20]) (L3 := [6,12,18,24]) (L4 :=
     [6,12,18,24])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 10 12 10 6 6 || v5B a b c d e 20 18 20 24 24)
     rfl (m2L q0) (m4 (hZ' 1) a1 b1 c1) (m2L q2) (m4 (hZ' 3) a3 b3 c3) (m4 (hZ' 4) a4 b4 c4)
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8] using ht :
     V5 r' 10 12 10 6 6 ∨ V5 r' 20 18 20 24 24) with s|s
   · exact v5e s ▸ gs2 2 ![6,6,10,12,10] (Or.inl f5)
   · exact v5e s ▸ gs2 2 ![6,6,10,12,10] (Or.inr f5)
 · have ht := lm5 (L0 := [10,20]) (L1 := [10,20]) (L2 := [6,12,18,24]) (L3 := [6,12,18,24]) (L4 :=
     [6,12,18,24])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 10 10 18 24 18 || v5B a b c d e 20 20 12 6 12)
     rfl (m2L q0) (m2L q1) (m4 (hZ' 2) a2 b2 c2) (m4 (hZ' 3) a3 b3 c3) (m4 (hZ' 4) a4 b4 c4)
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8] using ht :
     V5 r' 10 10 18 24 18 ∨ V5 r' 20 20 12 6 12) with s|s
   · exact v5e s ▸ gs2 2 ![6,12,20,20,12] (Or.inr f5)
   · exact v5e s ▸ gs2 2 ![6,12,20,20,12] (Or.inl f5)
private def ewQ (a b c d e : ℕ) : Bool :=
  let cyc (p q s t u : ℕ) : Bool :=
    v5B a b c d e p q s t u || v5B b c d e a p q s t u || v5B c d e a b p q s t u ||
    v5B d e a b c p q s t u || v5B e a b c d p q s t u
  !(ewB a b c d e) || ((b == a) && (c == a) && (d == a) && (e == a)) ||
  cyc 6 6 10 12 10 || cyc 24 24 20 18 20 || cyc 6 12 20 20 12 || cyc 24 18 10 10 18
private def ewL : List ℕ := [6, 10, 12, 18, 20, 24]
private lemma ewQ_a {a b c d e : ℕ} (h0 : a ∈ ([6, 10] : List ℕ))
    (h1 : b ∈ ewL) (h2 : c ∈ ewL) (h3 : d ∈ ewL) (h4 : e ∈ ewL) :
    ewQ a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private lemma ewQ_b {a b c d e : ℕ} (h0 : a ∈ ([12, 18] : List ℕ))
    (h1 : b ∈ ewL) (h2 : c ∈ ewL) (h3 : d ∈ ewL) (h4 : e ∈ ewL) :
    ewQ a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private lemma ewQ_c {a b c d e : ℕ} (h0 : a ∈ ([20, 24] : List ℕ))
    (h1 : b ∈ ewL) (h2 : c ∈ ewL) (h3 : d ∈ ewL) (h4 : e ∈ ewL) :
    ewQ a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private lemma f6 {r : Fin 5 → ℕ}
   (hr : ∀ j, r j = 15 ∨ (1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 0))
   (h15 : (univ.filter (fun j : Fin 5 => r j = 15)).card ≤ 2)
   (h0 : ∀ t < 5, (∑ j : Fin 5, jT_ u0_ j (r j) t) = ∑ j : Fin 5, jT_ u0_ j (r j) 0)
   (ha : Fin 5 → ℤ) (hb : Fin 5 → ℤ)
   (hab : ∀ j, ha j = (if r j = 16 ∨ r j = 26 then 1 else if r j = 4 ∨ r j = 14 then -1 else 0) ∧
     hb j = (if r j = 22 ∨ r j = 28 then 1 else if r j = 2 ∨ r j = 8 then -1 else 0))
   (hcase : (∀ j, ha j = 1 ∧ hb j = 0) ∨ (∀ j, ha j = 0 ∧ hb j = 1) ∨
     (∀ j, ha j = (![0,-1,1,0,0] : Fin 5 → ℤ) j ∧ hb j = (![-1,0,0,1,0] : Fin 5 → ℤ) j) ∨
     (∀ j, ha j = (![0,-1,0,0,-1] : Fin 5 → ℤ) j ∧ hb j = (![-1,0,0,0,0] : Fin 5 → ℤ) j) ∨
     (∀ j, ha j = (![0,0,0,1,0] : Fin 5 → ℤ) j ∧ hb j = (![-1,-1,0,0,0] : Fin 5 → ℤ) j) ∨
     (∀ j, ha j = 0 ∧ hb j = 0)) : G60 r := by
 have hbd : ∀ j, 1 ≤ r j ∧ r j ≤ 29 := fun j => by rcases hr j with h|h <;> omega
 have aC : ∀ j, (ha j = 1 ∧ hb j = 0 → r j = 16 ∨ r j = 26) ∧
     (ha j = -1 ∧ hb j = 0 → r j = 4 ∨ r j = 14) ∧
     (ha j = 0 ∧ hb j = 1 → r j = 22 ∨ r j = 28) ∧
     (ha j = 0 ∧ hb j = -1 → r j = 2 ∨ r j = 8) ∧
     (ha j = 0 ∧ hb j = 0 → r j = 6 ∨ r j = 10 ∨ r j = 12 ∨ r j = 15 ∨ r j = 18 ∨ r j = 20 ∨ r j =
       24) :=
   fun j => by have := hr j; have := hab j; omega
 let w0 : ℕ → ℤ := fun k => if k = 10 then 1 else if k = 20 then -1 else 0
 let w1 : ℕ → ℤ := fun k => if k = 24 ∨ k = 26 then 1 else if k = 4 ∨ k = 6 then -1 else 0
 let w2 : ℕ → ℤ := fun k => if k = 2 ∨ k = 12 then 1 else if k = 18 ∨ k = 28 then -1 else 0
 let w3 : ℕ → ℤ := fun k => if k = 12 ∨ k = 22 then 1 else if k = 8 ∨ k = 18 then -1 else 0
 let w4 : ℕ → ℤ := fun k => if k = 14 ∨ k = 24 then 1 else if k = 6 ∨ k = 16 then -1 else 0
 have hu0 : ∀ m : Fin 5, (∑ j : Fin 5, jT_ u0_ j (r j) ((2 * m.val) % 5)) =
     w0 (r m) + w1 (r (m + 1)) + w2 (r (m + 2)) + w3 (r (m + 3)) + w4 (r (m + 4)) := eu0s hr
 have e1 := (hu0 1).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e2 := (hu0 2).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e3 := (hu0 3).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e4 := (hu0 4).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 dsimp only [isValue, reduceAdd] at e1 e2 e3 e4
 have bG : (if r 0 = 15 then 1 else 0) + (if r 1 = 15 then 1 else 0) + (if r 2 =
   15 then 1 else 0) +
     (if r 3 = 15 then 1 else 0) + (if r 4 = 15 then 1 else 0) ≤ 2 := by
   rw [card_filter, sum_univ_five] at h15; exact h15
 clear h0 hu0 hr hab h15 hbd; have hew : ewB (r 0) (r 1) (r 2) (r 3) (r 4) = true := by
   have c0 : ∀ k, ew0 k = w0 k := fun k => by dsimp only [ew0, w0]; split_ifs <;> simp_all
   have c1 : ∀ k, ew1 k = w1 k := fun k => by dsimp only [ew1, w1]; split_ifs <;> simp_all
   have c2 : ∀ k, ew2 k = w2 k := fun k => by dsimp only [ew2, w2]; split_ifs <;> simp_all
   have c3 : ∀ k, ew3 k = w3 k := fun k => by dsimp only [ew3, w3]; split_ifs <;> simp_all
   have c4 : ∀ k, ew4 k = w4 k := fun k => by dsimp only [ew4, w4]; split_ifs <;> simp_all
   exact f7 (by simp_rw [c0,c1,c2,c3,c4]; exact e1) (by simp_rw [c0,c1,c2,c3,c4]; exact e2)
     (by simp_rw [c0,c1,c2,c3,c4]; exact e3) (by simp_rw [c0,c1,c2,c3,c4]; exact e4)
 rcases hcase with h|h|h|h|h|h
 · have ht := lm5 (L0 := [16,26]) (L1 := [16,26]) (L2 := [16,26]) (L3 := [16,26]) (L4 := [16,26])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 16 16 16 16 16 || v5B a b c d e 26 26 26 26 26)
     rfl (m2L ((aC 0).1 (h 0))) (m2L ((aC 1).1 (h 1))) (m2L ((aC 2).1 (h 2)))
     (m2L ((aC 3).1 (h 3))) (m2L ((aC 4).1 (h 4)))
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8] using ht :
     V5 r 16 16 16 16 16 ∨ V5 r 26 26 26 26 26) with hs|hs <;> exact CL hs
 · have ht := lm5 (L0 := [22,28]) (L1 := [22,28]) (L2 := [22,28]) (L3 := [22,28]) (L4 := [22,28])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 22 22 22 22 22 || v5B a b c d e 28 28 28 28 28)
     rfl (m2L ((aC 0).2.2.1 (h 0))) (m2L ((aC 1).2.2.1 (h 1))) (m2L ((aC 2).2.2.1 (h 2)))
     (m2L ((aC 3).2.2.1 (h 3))) (m2L ((aC 4).2.2.1 (h 4)))
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8] using ht :
     V5 r 22 22 22 22 22 ∨ V5 r 28 28 28 28 28) with hs|hs <;> exact CL hs
 · have ht := lm5 (L0 := [2,8]) (L1 := [4,14]) (L2 := [16,26]) (L3 := [22,28]) (L4 :=
     [6,10,12,15,18,20,24])
     (P := fun a b c d e => !(ewB a b c d e) || v5B a b c d e 2 4 16 22 15 ||
       v5B a b c d e 2 14 26 22 10 || v5B a b c d e 8 4 16 28 20 || v5B a b c d e 8 14 26 28 15)
     rfl (m2L ((aC 0).2.2.2.1 (h 0))) (m2L ((aC 1).2.1 (h 1))) (m2L ((aC 2).1 (h 2)))
     (m2L ((aC 3).2.2.1 (h 3))) (m7L ((aC 4).2.2.2.2 (h 4)))
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r 2 4 16 22 15 ∨ V5 r 2 14 26 22 10 ∨ V5 r 8 4 16 28 20 ∨
       V5 r 8 14 26 28 15) with hs|hs|hs|hs
   · exact v5e hs ▸ g52 _ ![5,2,1,7,6,0,4,3,9,8]
   · exact v5e hs ▸ g55 _ 2 10 ![0,4,9,2,7,3,5,6,8,1]
   · exact v5e hs ▸ g55 _ 4 8 ![4,9,2,6,1,0,3,5,7,8]
   · exact v5e hs ▸ g52 _ ![2,5,0,6,7,1,3,4,9,8]
 · have ht := lm5 (L0 := [2,8]) (L1 := [4,14]) (L2 := [6,10,12,15,18,20,24]) (L3 :=
     [6,10,12,15,18,20,24]) (L4 := [4,14])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 2 4 6 6 4 || v5B a b c d e 2 4 15 20 14 ||
       v5B a b c d e 2 14 20 15 4 || v5B a b c d e 8 4 10 15 14 || v5B a b c d e 8 14 15 10 4 ||
         v5B a b c d e 8 14 24 24 14)
     rfl (m2L ((aC 0).2.2.2.1 (h 0))) (m2L ((aC 1).2.1 (h 1))) (m7L ((aC 2).2.2.2.2 (h 2)))
     (m7L ((aC 3).2.2.2.2 (h 3))) (m2L ((aC 4).2.1 (h 4)))
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r 2 4 6 6 4 ∨ V5 r 2 4 15 20 14 ∨ V5 r 2 14 20 15 4 ∨
     V5 r 8 4 10 15 14 ∨ V5 r 8 14 15 10 4 ∨ V5 r 8 14 24 24 14) with hs|hs|hs|hs|hs|hs
   · exact v5e hs ▸ gs1 0 ![2,4,6,6,4] (Or.inl f5)
   · exact v5e hs ▸ g52 _ ![6,2,1,8,5,4,0,9,3,7]
   · exact v5e hs ▸ g52 _ ![9,5,4,8,2,1,7,6,3,0]
   · exact v5e hs ▸ g52 _ ![5,9,4,8,2,0,7,6,3,1]
   · exact v5e hs ▸ g52 _ ![2,6,0,8,5,4,1,9,3,7]
   · exact v5e hs ▸ gs1 3 ![6,6,16,22,16] (Or.inr f5)
 · have ht := lm5 (L0 := [2,8]) (L1 := [2,8]) (L2 := [6,10,12,15,18,20,24]) (L3 := [16,26]) (L4 :=
     [6,10,12,15,18,20,24])
     (P := fun a b c d e =>
       !(ewB a b c d e) || v5B a b c d e 2 2 12 16 12 || v5B a b c d e 2 8 15 16 10 ||
       v5B a b c d e 2 8 20 26 15 || v5B a b c d e 8 2 10 16 15 || v5B a b c d e 8 2 15 26 20 ||
         v5B a b c d e 8 8 18 26 18)
     rfl (m2L ((aC 0).2.2.2.1 (h 0))) (m2L ((aC 1).2.2.2.1 (h 1))) (m7L ((aC 2).2.2.2.2 (h 2)))
     (m2L ((aC 3).1 (h 3))) (m7L ((aC 4).2.2.2.2 (h 4)))
   rcases (by simpa only [hew, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r 2 2 12 16 12 ∨ V5 r 2 8 15 16 10 ∨ V5 r 2 8 20 26 15 ∨
     V5 r 8 2 10 16 15 ∨ V5 r 8 2 15 26 20 ∨ V5 r 8 8 18 26 18) with hs|hs|hs|hs|hs|hs
   · exact v5e hs ▸ gs1 0 ![2,2,12,16,12] (Or.inl f5)
   · exact v5e hs ▸ g52 _ ![2,6,0,8,5,4,1,9,3,7]
   · exact v5e hs ▸ g52 _ ![2,5,0,7,6,1,4,3,9,8]
   · exact v5e hs ▸ g52 _ ![5,3,7,1,6,0,4,2,9,8]
   · exact v5e hs ▸ g52 _ ![6,3,8,1,5,4,0,9,2,7]
   · exact v5e hs ▸ gs1 2 ![4,12,22,22,12] (Or.inr f5)
 · have hZ : ∀ j, r j = 6 ∨ r j = 10 ∨ r j = 12 ∨ r j = 15 ∨ r j = 18 ∨ r j = 20 ∨ r j = 24 :=
     fun j => (aC j).2.2.2.2 (h j)
   clear aC h; have cI : ∀ k : Fin 5, let r' := shiftTuple k r
       ∀ m : Fin 5,
         ez6 (r' m) + ex6 (r' (m + 2)) + ex6 (r' (m + 3)) + ey6 (r' (m + 1)) + ey6 (r' (m + 4)) =
         ez6 (r' 0) + ex6 (r' 2) + ex6 (r' 3) + ey6 (r' 1) + ey6 (r' 4) := fun k m => by
     have hw : ∀ j, ez6 (r j) = w0 (r j) ∧ ey6 (r j) = w1 (r j) ∧ ex6 (r j) = w2 (r j) ∧
         ex6 (r j) = w3 (r j) ∧ ey6 (r j) = w4 (r j) :=
       fun j => by rcases hZ j with q|q|q|q|q|q|q <;> simp [w0, w1, w2, w3, w4, ez6, ex6, ey6, q]
     have hm : ∀ u : Fin 5, ez6 (r (u + k)) + ex6 (r (u + 2 + k)) + ex6 (r (u + 3 + k)) +
         ey6 (r (u + 1 + k)) + ey6 (r (u + 4 + k)) =
         w0 (r (u + k)) + w1 (r (u + k + 1)) + w2 (r (u + k + 2)) + w3 (r (u + k + 3)) + w4 (r (u +
           k + 4)) :=
       fun u => by
         rw [(hw _).1, (hw _).2.1, (hw _).2.2.1, (hw _).2.2.2.1, (hw _).2.2.2.2,
           add_right_comm u 1 k, add_right_comm u 2 k, add_right_comm u 3 k,
             add_right_comm u 4 k]; ring1
     have ae : ∀ u : Fin 5,
       w0 (r u) + w1 (r (u + 1)) + w2 (r (u + 2)) + w3 (r (u + 3)) + w4 (r (u + 4)) =
         w0 (r 0) + w1 (r 1) + w2 (r 2) + w3 (r 3) + w4 (r 4)
       | 0 => rfl|1 => e1 | 2 => e2 | 3 => e3 | 4 => e4
     dsimp only [shiftTuple]; rw [hm m, ae (m + k), ← ae k]
     simpa only [zero_add] using (hm 0).symm
   clear e1 e2 e3 e4 w0 w1 w2 w3 w4
   have b15 : ∀ a b c d e : Bool,
     (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
       (if d then 1 else 0) + (if e then 1 else 0) ≤ 2 → (a = true ∨ b = true ∨ c = true ∨ d =
         true ∨ e = true) →
       (c = true ∧ d = true ∧ a = false ∧ b = false ∧ e = false) ∨
       (d = true ∧ e = true ∧ b = false ∧ c = false ∧ a = false) ∨
       (e = true ∧ a = true ∧ c = false ∧ d = false ∧ b = false) ∨
       (a = true ∧ b = true ∧ d = false ∧ e = false ∧ c = false) ∨
       (b = true ∧ c = true ∧ e = false ∧ a = false ∧ d = false) ∨
       (c = true ∧ e = true ∧ a = false ∧ b = false ∧ d = false) ∨
       (d = true ∧ a = true ∧ b = false ∧ c = false ∧ e = false) ∨
       (e = true ∧ b = true ∧ c = false ∧ d = false ∧ a = false) ∨
       (a = true ∧ c = true ∧ d = false ∧ e = false ∧ b = false) ∨
       (b = true ∧ d = true ∧ e = false ∧ a = false ∧ c = false) ∨
       (e = true ∧ a = false ∧ b = false ∧ c = false ∧ d = false) ∨
       (a = true ∧ b = false ∧ c = false ∧ d = false ∧ e = false) ∨
       (b = true ∧ c = false ∧ d = false ∧ e = false ∧ a = false) ∨
       (c = true ∧ d = false ∧ e = false ∧ a = false ∧ b = false) ∨
       (d = true ∧ e = false ∧ a = false ∧ b = false ∧ c = false) := by
     rintro (_|_) (_|_) (_|_) (_|_) (_|_) <;> simp
   by_cases h15s : (r 0 == 15) = true ∨ (r 1 == 15) = true ∨ (r 2 == 15) = true ∨ (r 3 == 15) =
     true ∨ (r 4 == 15) = true
   · have hc' : (if (r 0 == 15) = true then 1 else 0) + (if (r 1 == 15) = true then 1 else 0) +
         (if (r 2 == 15) = true then 1 else 0) + (if (r 3 == 15) = true then 1 else 0) +
         (if (r 4 == 15) = true then 1 else 0) ≤ 2 := by simpa only [beq_iff_eq] using bG
     have hd := b15 _ _ _ _ _ hc' h15s; simp only [beq_iff_eq, beq_eq_false_iff_ne] at hd
     have go : ∀ k : Fin 5,
       ((shiftTuple k r 2 = 15 ∧ shiftTuple k r 3 = 15 ∧ shiftTuple k r 0 ≠ 15 ∧
       shiftTuple k r 1 ≠ 15 ∧ shiftTuple k r 4 ≠ 15) ∨
         (shiftTuple k r 2 = 15 ∧ shiftTuple k r 4 = 15 ∧ shiftTuple k r 0 ≠ 15 ∧
           shiftTuple k r 1 ≠ 15 ∧ shiftTuple k r 3 ≠ 15) ∨
         (shiftTuple k r 4 = 15 ∧ shiftTuple k r 0 ≠ 15 ∧ shiftTuple k r 1 ≠ 15 ∧
           shiftTuple k r 2 ≠ 15 ∧ shiftTuple k r 3 ≠ 15)) →
         G60 r := fun k hk => g_sh k (EA _ (fun j => hZ _) (cI k)
           (hk.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))))
     rcases hd with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
     · exact go 0 (Or.inl h)
     · exact go 1 (Or.inl h)
     · exact go 2 (Or.inl h)
     · exact go 3 (Or.inl h)
     · exact go 4 (Or.inl h)
     · exact go 0 (Or.inr (Or.inl h))
     · exact go 1 (Or.inr (Or.inl h))
     · exact go 2 (Or.inr (Or.inl h))
     · exact go 3 (Or.inr (Or.inl h))
     · exact go 4 (Or.inr (Or.inl h))
     · exact go 0 (Or.inr (Or.inr h))
     · exact go 1 (Or.inr (Or.inr h))
     · exact go 2 (Or.inr (Or.inr h))
     · exact go 3 (Or.inr (Or.inr h))
     · exact go 4 (Or.inr (Or.inr h))
   · simp only [beq_iff_eq, not_or] at h15s
     rcases h15s with ⟨n0, n1, n2, n3, n4⟩
     by_cases hc : ((r 1 == r 0) && (r 2 == r 0) && (r 3 == r 0) && (r 4 == r 0)) = true
     · simp only [Bool.and_eq_true, beq_iff_eq] at hc
       exact CL ⟨rfl, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
     · let cyc (p q s t u a b c d e : ℕ) : Bool :=
         v5B a b c d e p q s t u || v5B b c d e a p q s t u || v5B c d e a b p q s t u ||
         v5B d e a b c p q s t u || v5B e a b c d p q s t u
       have hcy : ∀ {p q s t u : ℕ}, G60 ![p, q, s, t, u] →
           cyc p q s t u (r 0) (r 1) (r 2) (r 3) (r 4) = true → G60 r := fun hg h => by
         have mv : ∀ k : Fin 5, V5 (shiftTuple k r) _ _ _ _ _ → G60 r :=
           fun k hk => g_sh k (v5e hk ▸ hg)
         simp only [cyc, Bool.or_eq_true, or_assoc] at h; rcases h with h|h|h|h|h
         · exact mv 0 (n8.mp h)
         · exact mv 1 (n8.mp h)
         · exact mv 2 (n8.mp h)
         · exact mv 3 (n8.mp h)
         · exact mv 4 (n8.mp h)
       have m1 := m6L (hZ 1) n1
       have m2 := m6L (hZ 2) n2
       have hq : ewQ (r 0) (r 1) (r 2) (r 3) (r 4) = true := by
         rcases hZ 0 with h0 | h0 | h0 | h0 | h0 | h0 | h0
         · exact ewQ_a (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
         · exact ewQ_a (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
         · exact ewQ_b (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
         · exact absurd h0 n0
         · exact ewQ_b (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
         · exact ewQ_c (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
         · exact ewQ_c (by simp [h0]) m1 m2 (m6L (hZ 3) n3) (m6L (hZ 4) n4)
       change (!(ewB (r 0) (r 1) (r 2) (r 3) (r 4)) || ((r 1 == r 0) && (r 2 == r 0) &&
         (r 3 == r 0) && (r 4 == r 0)) || cyc 6 6 10 12 10 _ _ _ _ _ || cyc 24 24 20 18 20 _ _ _ _ _
         || cyc 6 12 20 20 12 _ _ _ _ _ || cyc 24 18 10 10 18 _ _ _ _ _) = true at hq
       rw [Bool.not_eq_true] at hc
       simp only [hew, hc, Bool.not_true, Bool.false_or, Bool.or_eq_true, or_assoc] at hq
       rcases hq with h|h|h|h
       · exact hcy (gs2 0 ![6,6,10,12,10] (Or.inl f5)) h
       · exact hcy (gs2 0 ![6,6,10,12,10] (Or.inr f5)) h
       · exact hcy (gs2 0 ![6,12,20,20,12] (Or.inl f5)) h
       · exact hcy (gs2 0 ![6,12,20,20,12] (Or.inr f5)) h
private lemma eabf {u : ℕ} (hu : u = 15 ∨ 1 ≤ u ∧ u ≤ 29 ∧ u % 2 = 0) (fl : Bool) :
   let v := if fl then 30 - u else u
   (if v = 16 ∨ v = 26 then (1 : ℤ) else if v = 4 ∨ v = 14 then -1 else 0) =
     (if fl then -1 else 1) * (if u = 16 ∨ u = 26 then 1 else if u = 4 ∨ u = 14 then -1 else 0) ∧
   (if v = 22 ∨ v = 28 then (1 : ℤ) else if v = 2 ∨ v = 8 then -1 else 0) =
     (if fl then -1 else 1) * (if u = 22 ∨ u = 28 then 1 else if u = 2 ∨ u = 8 then -1 else 0) :=
       by
 have h : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 ∨ u = 10 ∨ u = 12 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18 ∨ u =
   20 ∨ u = 22 ∨ u = 24 ∨ u = 26 ∨ u = 28 := by omega
 cases fl <;> (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
private lemma eBal {r : Fin 5 → ℕ}
   (hr : ∀ j, r j = 15 ∨ (1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 0))
   (h15 : (univ.filter (fun j : Fin 5 => r j = 15)).card ≤ 2)
   (h0 : ∀ t < 5, (∑ j : Fin 5, jT_ u0_ j (r j) t) = ∑ j : Fin 5, jT_ u0_ j (r j) 0)
   (h2 : ∀ t < 5, (∑ j : Fin 5, jT_ u2_ j (r j) t) = ∑ j : Fin 5, jT_ u2_ j (r j) 0) :
   G60 r := by
 let a : Fin 5 → ℤ := fun j => if r j = 16 ∨ r j = 26 then 1 else if r j = 4 ∨ r j =
   14 then -1 else 0
 let b : Fin 5 → ℤ := fun j => if r j = 22 ∨ r j = 28 then 1 else if r j = 2 ∨ r j =
   8 then -1 else 0
 have hsk : Sk5 a b := by
   refine ⟨fun j => by dsimp only [a, b]; split_ifs <;> omega, fun m => ?_⟩
   have hfm : ∀ n : Fin 5, (∑ j : Fin 5, jT_ u2_ j (r j) ((2 * n.val) % 5)) =
       a (n + 4) - a (n + 1) + b (n + 2) - b (n + 3) := fun n => by
     have hpt : ∀ j : Fin 5, jT_ u2_ j (r j) ((2 * n.val) % 5) =
         a j * ((if (2 * n.val) % 5 = (2 * j.val + 2) % 5 then 1 else 0) -
                (if (2 * n.val) % 5 = (2 * j.val + 3) % 5 then 1 else 0)) +
         b j * ((if (2 * n.val) % 5 = (2 * j.val + 1) % 5 then 1 else 0) -
                (if (2 * n.val) % 5 = (2 * j.val + 4) % 5 then 1 else 0)) := fun j => by
       have jV : r j = 15 ∨ r j = 2 ∨ r j = 4 ∨ r j = 6 ∨ r j = 8 ∨ r j = 10 ∨ r j = 12 ∨ r j =
         14 ∨
           r j = 16 ∨ r j = 18 ∨ r j = 20 ∨ r j = 22 ∨ r j = 24 ∨ r j = 26 ∨ r j = 28 := by
         have := hr j; omega
       dsimp only [a, b, jT_, u2_]; clear h0 h2 h15 hr
       set t := (2 * n.val) % 5; set u := 2 * j.val; clear_value t u; clear n
       have hmo : ∀ c : ℕ, (u + c) % 5 = (u + c % 5) % 5 := fun _ => by omega
       rcases jV with h|h14
       · rw [h]; norm_num
       rcases h14 with h|h|h|h|h|h|h|h|h|h|h|h|h|h
       all_goals rw [h, hmo (3 * _), hmo (3 * _)]
       all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self, add_zero,
         (itn t).1, (itn t).2.1, (itn t).2.2.1, (itn t).2.2.2]
       all_goals ring1
     simp_rw [hpt, sum_univ_five]
     rcases (by fin_cases n <;>
                 simp : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl|rfl|rfl|rfl|rfl <;>
       (dsimp only [isValue, reduceAdd]; norm_num [ext_iff]; first | rfl|ring1)
   have f0 := (hfm 0).symm; have f1 := (hfm 1).symm.trans (h2 _ (by omega))
   have f2 := (hfm 2).symm.trans (h2 _ (by omega)); have f3 := (hfm 3).symm.trans (h2 _ (by omega))
   have f4 := (hfm 4).symm.trans (h2 _ (by omega))
   simp only [isValue, reduceAdd, zero_add] at f0 f1 f2 f3 f4
   have e1 := f1.trans f0.symm; have e2 := f2.trans f0.symm; have e3 := f3.trans f0.symm
   have e4 := f4.trans f0.symm
   clear f0 f1 f2 f3 f4 hfm hr h0 h2 h15
   rcases (by fin_cases m <;>
               simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (dsimp only [isValue, reduceAdd]; omega)
 have cG : ∀ (k : Fin 5) (c : Bool),
     let r' : Fin 5 → ℕ := fun j => if c then 30 - r (j + k) else r (j + k)
     let a' : Fin 5 → ℤ := fun j => if c then -a (j + k) else a (j + k)
     let b' : Fin 5 → ℤ := fun j => if c then -b (j + k) else b (j + k)
     ((∀ j, a' j = 1 ∧ b' j = 0) ∨ (∀ j, a' j = 0 ∧ b' j = 1) ∨
      (∀ j, a' j = (![0,-1,1,0,0] : Fin 5 → ℤ) j ∧ b' j = (![-1,0,0,1,0] : Fin 5 → ℤ) j) ∨
      (∀ j, a' j = (![0,-1,0,0,-1] : Fin 5 → ℤ) j ∧ b' j = (![-1, 0, 0, 0,
        0] : Fin 5 → ℤ) j) ∨
      (∀ j, a' j = (![0,0,0,1,0] : Fin 5 → ℤ) j ∧ b' j = (![-1,-1,0,0,0] : Fin 5 → ℤ) j) ∨
      (∀ j, a' j = 0 ∧ b' j = 0)) → G60 r := by
   intro k c r' a' b' hcs
   have hr' : ∀ j, r' j = 15 ∨ (1 ≤ r' j ∧ r' j ≤ 29 ∧ r' j % 2 = 0) := fun j => by
     have := hr (j + k); dsimp only [r']; cases c <;> simp <;> omega
   have h15' : (univ.filter (fun j : Fin 5 => r' j = 15)).card ≤ 2 := by
     have heq : (univ.filter (fun j : Fin 5 => r' j = 15)).card =
         (univ.filter (fun j : Fin 5 => r j = 15)).card := by
       refine Finset.card_bij (fun j _ => j + k) (fun j hj => ?_)
         (fun _ _ _ _ h => add_right_cancel h) (fun j hj => ⟨j - k, ?_, sub_add_cancel j k⟩)
       · simp only [mem_filter, mem_univ, true_and, r'] at hj ⊢
         have := hr (j + k); cases c <;> (simp only [r', ↓reduceIte, false_eq_true] at *; omega)
       · simp only [mem_filter, mem_univ, true_and, r', sub_add_cancel] at hj ⊢
         cases c <;> simp [hj]
     omega
   have h0' : ∀ t < 5, (∑ j : Fin 5, jT_ u0_ j (r' j) t) =
       ∑ j : Fin 5, jT_ u0_ j (r' j) 0 := fun t ht => by
     have hjc : ∀ j s, s < 5 → jT_ u0_ j (r' j) s =
         (if c then -1 else 1) * jT_ u0_ (j + k) (r (j + k)) ((s + 2 * k.val) % 5) := by
       intro j s hs
       have hsh : ∀ m, jT_ u0_ (j + k) m ((s + 2 * k.val) % 5) = jT_ u0_ j m s :=
         fun m => by simpa only [add_sub_cancel_right, mod_eq_of_lt hs] using ze u0_ k (j + k) m s
       cases c
       · simp only [r', false_eq_true, ↓reduceIte, one_mul]; exact (hsh _).symm
       · simp only [r', ↓reduceIte, neg_one_mul]; rw [hsh]
         obtain ⟨h1, h2⟩ : 1 ≤ r (j + k) ∧ r (j + k) ≤ 29 := by have := hr (j + k); omega
         have e1 : u0_ (5 * (30 - r (j + k))) = -u0_ (5 * (60 - r (j + k))) := by
           dsimp only [u0_]; split_ifs <;> omega
         have e2 : u0_ (5 * (60 - (30 - r (j + k)))) = -u0_ (5 * r (j + k)) := by
           dsimp only [u0_]; split_ifs <;> omega
         have c1 : (2 * j.val + 3 * (30 - r (j + k))) % 5 =
             (2 * j.val + 3 * (60 - r (j + k))) % 5 := by omega
         have c2 : (2 * j.val + 3 * (60 - (30 - r (j + k)))) % 5 =
             (2 * j.val + 3 * r (j + k)) % 5 := by omega
         dsimp only [jT_]; rw [e1, e2, c1, c2]; split_ifs <;> ring1
     have bM : ∀ s, (∑ j : Fin 5, jT_ u0_ (j + k) (r (j + k)) s) =
         ∑ j : Fin 5, jT_ u0_ j (r j) s := fun s =>
       sum_equiv ⟨fun j => j + k, fun j => j - k, fun j => by simp,
                                                               fun j => by simp⟩ _ _ (fun _ => rfl)
     simp_rw [hjc _ t ht, hjc _ 0 (by omega), ← mul_sum, bM]
     rw [h0 _ (mod_lt _ (by omega)), h0 _ (mod_lt _ (by omega))]
   have hab' : ∀ j,
     a' j = (if r' j = 16 ∨ r' j = 26 then 1 else if r' j = 4 ∨ r' j = 14 then -1 else 0) ∧
       b' j = (if r' j = 22 ∨ r' j = 28 then 1 else if r' j = 2 ∨ r' j = 8 then -1 else 0) :=
         fun j => by
     obtain ⟨e1, e2⟩ := eabf (hr (j + k)) c
     dsimp only [r', a', b']; rw [e1, e2]
     cases c <;> exact ⟨by dsimp [a]; ring1, by dsimp [b]; ring1⟩
   have hg := f6 hr' h15' h0' a' b' hab' hcs
   refine g_sh k ?_
   cases c
   · exact hg
   · exact g_cp (fun j => by have := hr (j + k); dsimp [shiftTuple]; omega) hg
 rcases fin5_skew_classify hsk with hc|⟨k, s, rfl|rfl, hq|hq|hq⟩
 · rcases hsk.1 0 with h00|h10|hm10|h01|hm01
   · exact cG 0 false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
       fun j => by simpa [h00.1, h00.2] using hc j)))))
   · exact cG 0 false (Or.inl fun j => by simpa [h10.1, h10.2] using hc j)
   · exact cG 0 true (Or.inl fun j => by simp [(hc j).1, (hc j).2, hm10.1, hm10.2])
   · exact cG 0 false (Or.inr (Or.inl fun j => by simpa [h01.1, h01.2] using hc j))
   · exact cG 0 true (Or.inr (Or.inl fun j => by simp [(hc j).1, (hc j).2, hm01.1, hm01.2]))
 · exact cG k false (Or.inr (Or.inr (Or.inl fun j => by simpa using hq j)))
 · exact cG k false (Or.inr (Or.inr (Or.inr (Or.inl fun j => by simpa using hq j))))
 · exact cG k false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun j => by simpa using hq j)))))
 · exact cG k true (Or.inr (Or.inr (Or.inl fun j => by have := hq j; simp [this.1, this.2])))
 · exact cG k true (Or.inr (Or.inr (Or.inr (Or.inl
     fun j => by have := hq j; simp [this.1, this.2]))))
 · exact cG k true (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
     fun j => by have := hq j; simp [this.1, this.2])))))
private lemma zw (ez ex ey : Fin 5 → ℤ)
   (e1 : ez 1 + ex 3 + ex 4 + ey 2 + ey 0 = ez 0 + ex 2 + ex 3 + ey 1 + ey 4)
   (e2 : ez 2 + ex 4 + ex 0 + ey 3 + ey 1 = ez 0 + ex 2 + ex 3 + ey 1 + ey 4)
   (e3 : ez 3 + ex 0 + ex 1 + ey 4 + ey 2 = ez 0 + ex 2 + ex 3 + ey 1 + ey 4)
   (e4 : ez 4 + ex 1 + ex 2 + ey 0 + ey 3 = ez 0 + ex 2 + ex 3 + ey 1 + ey 4)
   (h1 : ∀ j, (ez j = 0 ∧ ex j = 0 ∧ ey j = 0) ∨ ((ez j = 0 ∧ ex j = 0 ∧ (ey j = 1 ∨ ey j = -1)) ∨
      (ez j = 0 ∧ ey j = 0 ∧ (ex j = 1 ∨ ex j = -1)) ∨
      (ex j = 0 ∧ ey j = 0 ∧ (ez j = 1 ∨ ez j = -1))))
   (h3 : 3 ≤ (if ez 0 = 0 ∧ ex 0 = 0 ∧ ey 0 = 0 then 1 else 0) +
     (if ez 1 = 0 ∧ ex 1 = 0 ∧ ey 1 = 0 then 1 else 0) +
     (if ez 2 = 0 ∧ ex 2 = 0 ∧ ey 2 = 0 then 1 else 0) +
     (if ez 3 = 0 ∧ ex 3 = 0 ∧ ey 3 = 0 then 1 else 0) +
     (if ez 4 = 0 ∧ ex 4 = 0 ∧ ey 4 = 0 then 1 else 0)) :
   ∀ j, ez j = 0 ∧ ex j = 0 ∧ ey j = 0 := by
 have hne : ∀ {a b c : ℤ},
   ((a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1)) ∨ (a = 0 ∧ c = 0 ∧ (b = 1 ∨ b = -1)) ∨ (b = 0 ∧ c = 0 ∧ (a =
   1 ∨ a = -1))) →
     (if a = 0 ∧ b = 0 ∧ c = 0 then (1:ℕ) else 0) = 0 := fun h => if_neg (by omega)
 have d0 := h1 0; have d1 := h1 1; have d2 := h1 2; have d3 := h1 3; have d4 := h1 4; clear h1
 have aG : (ez 0 = 0 ∧ ex 0 = 0 ∧ ey 0 = 0) ∧ (ez 1 = 0 ∧ ex 1 = 0 ∧ ey 1 = 0) ∧
     (ez 2 = 0 ∧ ex 2 = 0 ∧ ey 2 = 0) ∧ (ez 3 = 0 ∧ ex 3 = 0 ∧ ey 3 = 0) ∧
     (ez 4 = 0 ∧ ex 4 = 0 ∧ ey 4 = 0) := by
   rcases d0 with z0|n0 <;> rcases d1 with z1|n1 <;> rcases d2 with z2|n2 <;>
     rcases d3 with z3|n3 <;> rcases d4 with z4|n4
   · exact ⟨z0, z1, z2, z3, z4⟩
   all_goals exfalso; first
     | (clear e1 e2 e3 e4;
        first | rw [hne n0, hne n1, hne n2] at h3 | rw [hne n0, hne n1, hne n3] at h3
              | rw [hne n0, hne n1, hne n4] at h3 | rw [hne n0, hne n2, hne n3] at h3
              | rw [hne n0, hne n2, hne n4] at h3 | rw [hne n0, hne n3, hne n4] at h3
              | rw [hne n1, hne n2, hne n3] at h3 | rw [hne n1, hne n2, hne n4] at h3
              | rw [hne n1, hne n3, hne n4] at h3 | rw [hne n2, hne n3, hne n4] at h3;
        split_ifs at h3 <;> omega)
     | (clear h3 hne; omega)
 intro j; fin_cases j <;>
   [exact aG.1; exact aG.2.1; exact aG.2.2.1; exact aG.2.2.2.1; exact aG.2.2.2.2]
private lemma el15 {r : Fin 5 → ℕ}
   (hr : ∀ j, r j = 15 ∨ (1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 0))
   (h15 : 3 ≤ (univ.filter (fun j : Fin 5 => r j = 15)).card)
   (h0 : ∀ t < 5, (∑ j : Fin 5, jT_ u0_ j (r j) t) = ∑ j : Fin 5, jT_ u0_ j (r j) 0)
   (h2 : ∀ t < 5, (∑ j : Fin 5, jT_ u2_ j (r j) t) = ∑ j : Fin 5, jT_ u2_ j (r j) 0) :
   ∀ j, r j = 15 := by
 let a : Fin 5 → ℤ := fun j => if r j = 16 ∨ r j = 26 then 1 else if r j = 4 ∨ r j =
   14 then -1 else 0
 let b : Fin 5 → ℤ := fun j => if r j = 22 ∨ r j = 28 then 1 else if r j = 2 ∨ r j =
   8 then -1 else 0
 have hsk : Sk5 a b := by
   refine ⟨fun j => by dsimp only [a, b]; split_ifs <;> omega, fun m => ?_⟩
   have hfm : ∀ n : Fin 5, (∑ j : Fin 5, jT_ u2_ j (r j) ((2 * n.val) % 5)) =
       a (n + 4) - a (n + 1) + b (n + 2) - b (n + 3) := fun n => by
     have hpt : ∀ j : Fin 5, jT_ u2_ j (r j) ((2 * n.val) % 5) =
         a j * ((if (2 * n.val) % 5 = (2 * j.val + 2) % 5 then 1 else 0) -
                (if (2 * n.val) % 5 = (2 * j.val + 3) % 5 then 1 else 0)) +
         b j * ((if (2 * n.val) % 5 = (2 * j.val + 1) % 5 then 1 else 0) -
                (if (2 * n.val) % 5 = (2 * j.val + 4) % 5 then 1 else 0)) := fun j => by
       have jV : r j = 15 ∨ r j = 2 ∨ r j = 4 ∨ r j = 6 ∨ r j = 8 ∨ r j = 10 ∨ r j = 12 ∨ r j =
         14 ∨ r j = 16 ∨ r j = 18 ∨ r j = 20 ∨ r j = 22 ∨ r j = 24 ∨ r j = 26 ∨ r j = 28 :=
         by have := hr j; omega
       dsimp only [a, b, jT_, u2_]; clear h0 h2 h15 hr
       set t := (2 * n.val) % 5; set u := 2 * j.val; clear_value t u; clear n
       have hmo : ∀ c : ℕ, (u + c) % 5 = (u + c % 5) % 5 := fun _ => by omega
       rcases jV with q|q14
       · rw [q]; norm_num
       rcases q14 with q|q|q|q|q|q|q|q|q|q|q|q|q|q
       all_goals rw [q, hmo (3 * _), hmo (3 * _)]
       all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self, add_zero,
         (itn t).1, (itn t).2.1, (itn t).2.2.1, (itn t).2.2.2]
       all_goals ring1
     simp_rw [hpt, sum_univ_five]
     rcases (by fin_cases n <;>
                 simp : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl|rfl|rfl|rfl|rfl <;>
       (dsimp only [isValue, reduceAdd]; norm_num [ext_iff]; first | rfl|ring1)
   have f0 := (hfm 0).symm; have f1 := (hfm 1).symm.trans (h2 _ (by omega))
   have f2 := (hfm 2).symm.trans (h2 _ (by omega)); have f3 := (hfm 3).symm.trans (h2 _ (by omega))
   have f4 := (hfm 4).symm.trans (h2 _ (by omega))
   dsimp only [isValue, reduceAdd] at f0 f1 f2 f3 f4
   have e1 := f1.trans f0.symm; have e2 := f2.trans f0.symm; have e3 := f3.trans f0.symm
   have e4 := f4.trans f0.symm
   clear f0 f1 f2 f3 f4 hfm hr h0 h2 h15; rcases
     (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (dsimp only [isValue, reduceAdd]; omega)
 have hc3 : 3 ≤ (if r 0 = 15 then 1 else 0) + (if r 1 = 15 then 1 else 0) +
     (if r 2 = 15 then 1 else 0) + (if r 3 = 15 then 1 else 0) + (if r 4 = 15 then 1 else 0) := by
   rw [card_filter, sum_univ_five] at h15; exact h15
 have eN : ∀ j, a j = 0 ∧ b j = 0 := by
   have hz15 : ∀ j, r j = 15 → a j = 0 ∧ b j = 0 := fun j h => by simp [a, b, h]
   have hle : (univ.filter (fun j : Fin 5 => r j = 15)).card ≤
       (univ.filter (fun j : Fin 5 => a j = 0 ∧ b j = 0)).card :=
     card_le_card fun j hj => by
       simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hz15 j hj
   have h3z : 3 ≤ (univ.filter (fun j : Fin 5 => a j = 0 ∧ b j = 0)).card := le_trans h15 hle
   rcases fin5_skew_classify hsk with hc|⟨k, s, hs, hq|hq|hq⟩
   · obtain ⟨j0,
       hj₀⟩ := card_pos.mp (show 0 < (univ.filter (fun j : Fin 5 => a j = 0 ∧ b j =
       0)).card by omega)
     simp only [mem_filter, mem_univ, true_and] at hj₀
     exact fun j => ⟨(hc j).1.trans ((hc j0).1.symm.trans hj₀.1),
       (hc j).2.trans ((hc j0).2.symm.trans hj₀.2)⟩
   all_goals
     exfalso
     have bM : (univ.filter (fun j : Fin 5 => a j = 0 ∧ b j = 0)).card =
         (univ.filter (fun j : Fin 5 => a (j + k) = 0 ∧ b (j + k) = 0)).card :=
       Finset.card_bij (fun j _ => j - k) (fun j hj => by simpa using hj)
         (fun _ _ _ _ e => sub_left_inj.mp e) (fun j hj => ⟨j + k, by simpa using hj, by simp⟩)
     rw [bM, card_filter, sum_univ_five] at h3z
     have q0 := hq 0; have q1 := hq 1; have q2 := hq 2; have q3 := hq 3; have q4 := hq 4
     rcases hs with rfl|rfl <;> simp_all
 have hZ : ∀ j, r j = 6 ∨ r j = 10 ∨ r j = 12 ∨ r j = 15 ∨ r j = 18 ∨ r j = 20 ∨ r j = 24 :=
   fun j => by have := hr j; have := eN j; dsimp only [a, b] at this; omega
 let ez : ℕ → ℤ := fun k => if k = 10 then 1 else if k = 20 then -1 else 0
 let ex : ℕ → ℤ := fun k => if k = 12 then 1 else if k = 18 then -1 else 0
 let ey : ℕ → ℤ := fun k => if k = 24 then 1 else if k = 6 then -1 else 0
 have hu0 : ∀ m : Fin 5, (∑ j : Fin 5, jT_ u0_ j (r j) ((2 * m.val) % 5)) =
     ez (r m) + ex (r (m + 2)) + ex (r (m + 3)) + ey (r (m + 1)) + ey (r (m + 4)) := fun m => by
   have hpt : ∀ j : Fin 5, jT_ u0_ j (r j) ((2 * m.val) % 5) =
       (if (2 * m.val) % 5 = (2 * j.val) % 5 then ez (r j) else 0) +
       (if (2 * m.val) % 5 = (2 * j.val + 1) % 5 then ex (r j) else 0) + (if (2 * m.val) % 5 = (2 *
         j.val + 4) % 5 then ex (r j) else 0) +
       (if (2 * m.val) % 5 = (2 * j.val + 2) % 5 then ey (r j) else 0) + (if (2 * m.val) % 5 = (2 *
         j.val + 3) % 5 then ey (r j) else 0) := fun j => by
     have hj := hZ j; dsimp only [jT_, u0_, ez, ex, ey]
     set t := (2 * m.val) % 5; set a := 2 * j.val
     clear_value t a; clear h0 h2 h15 hr hsk hc3 eN hZ m
     have hm : ∀ c, (a + c) % 5 = (a + c % 5) % 5 := fun _ => by omega
     rcases hj with q|q|q|q|q|q|q
     all_goals rw [q, hm (3 * _), hm (3 * _)]
     all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self, add_zero,
       (itn t).1, (itn t).2.1, (itn t).2.2.1, (itn t).2.2.2]
     all_goals ring1
   simp_rw [hpt, sum_univ_five]
   rcases (by fin_cases m <;>
               simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (dsimp only [isValue, reduceAdd]; norm_num [ext_iff]; first | rfl|ring1)
 have e1 := (hu0 1).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e2 := (hu0 2).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e3 := (hu0 3).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 have e4 := (hu0 4).symm.trans ((h0 _ (by omega)).trans (hu0 0))
 dsimp only [isValue, reduceAdd] at e1 e2 e3 e4; clear h0 h2 h15 hr hsk eN hu0
 have h0z := zw (fun j => ez (r j)) (fun j => ex (r j)) (fun j => ey (r j)) e1 e2 e3 e4
   (fun j => by rcases hZ j with q|q|q|q|q|q|q <;> simp [q, ez, ex, ey])
   (by
     have hiff : ∀ j, (ez (r j) = 0 ∧ ex (r j) = 0 ∧ ey (r j) = 0) ↔ r j = 15 :=
       fun j => by rcases hZ j with q|q|q|q|q|q|q <;> simp [q, ez, ex, ey]
     simp only [hiff]; exact hc3)
 intro j; have := h0z j; rcases hZ j with q|q|q|q|q|q|q <;> simp_all [ez, ex, ey]
private def oC (k : ℕ) : ℕ :=
 if k = 7 ∨ k = 17 then 1 else if k = 13 ∨ k = 23 then 2
 else if k = 19 ∨ k = 29 then 3 else if k = 1 ∨ k = 11 then 4
 else if k = 5 then 5 else if k = 25 then 6 else 0
private lemma hH {u : ℕ} (hu : 1 ≤ u ∧ u ≤ 29 ∧ u % 2 = 1) :
   (oC u = 0 → u = 3 ∨ u = 9 ∨ u = 15 ∨ u = 21 ∨ u = 27) ∧
   (oC u = 5 → u = 5) ∧ (oC u = 6 → u = 25) ∧
   (oC u = 1 → u = 7 ∨ u = 17) ∧ (oC u = 2 → u = 13 ∨ u = 23) ∧
   (oC u = 3 → u = 19 ∨ u = 29) ∧ (oC u = 4 → u = 1 ∨ u = 11) := by
 have h : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15 ∨ u = 17 ∨ u = 19 ∨ u =
   21 ∨ u = 23 ∨ u = 25 ∨ u = 27 ∨ u = 29 := by omega
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [oC]
private lemma hJ (r' : Fin 5 → ℕ) (hr' : ∀ j, 1 ≤ r' j ∧ r' j ≤ 29 ∧ r' j % 2 = 1)
 (hv : ∀ t < 5, (∑ j : Fin 5, jT_ (fun a => u1_ a + 2 * u3_ a) j (r' j) t) = 0)
 (hpat : oC (r' 0) = 0 ∧ oC (r' 1) = 0 ∧ oC (r' 2) = 0 ∧ oC (r' 3) = 0 ∧ oC (r' 4) = 0 ∨
    oC (r' 0) = 0 ∧ oC (r' 1) = 1 ∧ oC (r' 2) = 2 ∧ oC (r' 3) = 6 ∧ oC (r' 4) = 3 ∨
    oC (r' 0) = 0 ∧ oC (r' 1) = 1 ∧ oC (r' 2) = 4 ∧ oC (r' 3) = 4 ∧ oC (r' 4) = 1 ∨
    oC (r' 0) = 0 ∧ oC (r' 1) = 3 ∧ oC (r' 2) = 2 ∧ oC (r' 3) = 4 ∧ oC (r' 4) = 5 ∨
    oC (r' 0) = 0 ∧ oC (r' 1) = 3 ∧ oC (r' 2) = 6 ∧ oC (r' 3) = 2 ∧ oC (r' 4) = 1 ∨
    oC (r' 0) = 0 ∧ oC (r' 1) = 5 ∧ oC (r' 2) = 4 ∧ oC (r' 3) = 2 ∧ oC (r' 4) = 3 ∨
    oC (r' 0) = 1 ∧ oC (r' 1) = 1 ∧ oC (r' 2) = 1 ∧ oC (r' 3) = 1 ∧ oC (r' 4) = 1 ∨
    oC (r' 0) = 1 ∧ oC (r' 1) = 3 ∧ oC (r' 2) = 3 ∧ oC (r' 3) = 1 ∧ oC (r' 4) = 5 ∨
    oC (r' 0) = 3 ∧ oC (r' 1) = 3 ∧ oC (r' 2) = 3 ∧ oC (r' 3) = 3 ∧ oC (r' 4) = 3 ∨
    oC (r' 0) = 5 ∧ oC (r' 1) = 5 ∧ oC (r' 2) = 5 ∧ oC (r' 3) = 5 ∧ oC (r' 4) = 5) :
 G60 r' := by
 let vF : ℕ → ℤ := fun a => u1_ a + 2 * u3_ a
 let vx : ℕ → ℤ := fun k =>
   if k = 3 then 2 else if k = 27 then -2 else if k = 7 ∨ k = 13 then 1 else if k = 17 ∨ k =
     23 then -1 else 0
 let vy : ℕ → ℤ := fun k =>
   if k = 9 then 2 else if k = 21 then -2 else if k = 1 ∨ k = 19 then 1 else if k = 11 ∨ k =
     29 then -1 else 0
 have hvc : ∀ j t, t < 5 → jT_ vF j (r' j) t =
     (if t = (2 * j.val + 4) % 5 then vx (r' j) else if t = (2 * j.val + 1) % 5 then -vx (r' j)
      else if t = (2 * j.val + 3) % 5 then vy (r' j) else if t = (2 * j.val +
        2) % 5 then -vy (r' j)
      else 0) := fun j t ht => by
   obtain ⟨k1, k2, ko⟩ := hr' j; set k := r' j; clear_value k
   have hm : ∀ c, (2 * j.val + c) % 5 = (2 * j.val + c % 5) % 5 := fun _ => by omega
   have h15 : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨
       k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 := by omega
   clear k1 k2 ko hr' hv hpat; dsimp only [jT_, vF, u1_, u3_, vx, vy]
   rcases h15 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self]
   all_goals split_ifs <;> omega
 have z0 := hv 0 (by norm_num); have z1 := hv 1 (by norm_num); have z2 := hv 2 (by norm_num)
 have z3 := hv 3 (by norm_num); have z4 := hv 4 (by norm_num)
 have zp : ∀ t (ht : t < 5), (∑ j : Fin 5, jT_ vF j (r' j) t) =
     (if t = 4 then vx (r' 0) else if t = 1 then -vx (r' 0) else if t =
       3 then vy (r' 0) else if t = 2 then -vy (r' 0) else 0) +
     (if t = 1 then vx (r' 1) else if t = 3 then -vx (r' 1) else if t =
       0 then vy (r' 1) else if t = 4 then -vy (r' 1) else 0) +
     (if t = 3 then vx (r' 2) else if t = 0 then -vx (r' 2) else if t =
       2 then vy (r' 2) else if t = 1 then -vy (r' 2) else 0) +
     (if t = 0 then vx (r' 3) else if t = 2 then -vx (r' 3) else if t =
       4 then vy (r' 3) else if t = 3 then -vy (r' 3) else 0) +
     (if t = 2 then vx (r' 4) else if t = 4 then -vx (r' 4) else if t =
       1 then vy (r' 4) else if t = 0 then -vy (r' 4) else 0) :=
   fun t ht => by rw [sum_univ_five, hvc 0 t ht, hvc 1 t ht, hvc 2 t ht, hvc 3 t ht,
     hvc 4 t ht]; rfl
 rw [zp 0 (by omega)] at z0; rw [zp 1 (by omega)] at z1; rw [zp 2 (by omega)] at z2
 rw [zp 3 (by omega)] at z3; rw [zp 4 (by omega)] at z4; norm_num at z0 z1 z2 z3 z4; clear zp
 let vxb (k : ℕ) : ℤ := if k == 3 then 2 else if k == 27 then -2
   else if (k == 7) || (k == 13) then 1 else if (k == 17) || (k == 23) then -1 else 0
 let vyb (k : ℕ) : ℤ := if k == 9 then 2 else if k == 21 then -2
   else if (k == 1) || (k == 19) then 1 else if (k == 11) || (k == 29) then -1 else 0
 let ovB (a b c d e : ℕ) : Bool :=
   (vyb b - vxb c + vxb d - vyb e == 0) && (-vxb a + vxb b - vyb c + vyb e == 0) &&
   (-vyb a + vyb c - vxb d + vxb e == 0) && (vyb a - vxb b + vxb c - vyb d == 0) &&
   (vxb a - vyb b + vyb d - vxb e == 0)
 have hov : ovB (r' 0) (r' 1) (r' 2) (r' 3) (r' 4) = true := by
   have cx : ∀ j, vxb (r' j) = vx (r' j) := fun j => by
     obtain ⟨a,b,_⟩ := hr' j; clear z0 z1 z2 z3 z4 hv hpat hr'; interval_cases (r' j) <;> rfl
   have cy : ∀ j, vyb (r' j) = vy (r' j) := fun j => by
     obtain ⟨a,b,_⟩ := hr' j; clear z0 z1 z2 z3 z4 hv hpat hr' cx; interval_cases (r' j) <;> rfl
   dsimp only [ovB]; simp only [cx, cy, Bool.and_eq_true, beq_iff_eq, and_assoc]
   exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
 have c0 : ∀ {j}, oC (r' j) = 0 → r' j ∈ ([3,9,15,21,27] : List ℕ) :=
   fun h => by rcases (hH (hr' _)).1 h with e|e|e|e|e <;> simp [e]
 have c1 : ∀ {j},
   oC (r' j) = 1 → r' j ∈ ([7,17] : List ℕ) := fun h => m2L ((hH (hr' _)).2.2.2.1 h)
 have c2 : ∀ {j},
   oC (r' j) = 2 → r' j ∈ ([13,23] : List ℕ) := fun h => m2L ((hH (hr' _)).2.2.2.2.1 h)
 have c3 : ∀ {j},
   oC (r' j) = 3 → r' j ∈ ([19,29] : List ℕ) := fun h => m2L ((hH (hr' _)).2.2.2.2.2.1 h)
 have c4 : ∀ {j},
   oC (r' j) = 4 → r' j ∈ ([1,11] : List ℕ) := fun h => m2L ((hH (hr' _)).2.2.2.2.2.2 h)
 have c5 : ∀ {j}, oC (r' j) = 5 → r' j ∈ ([5] : List ℕ) := fun h => by simp [(hH (hr' _)).2.1 h]
 have c6 : ∀ {j}, oC (r' j) = 6 → r' j ∈ ([25] : List ℕ) :=
   fun h => by simp [(hH (hr' _)).2.2.1 h]
 clear z0 z1 z2 z3 z4
 rcases hpat with ⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|
   ⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|⟨p0,p1,p2,p3,p4⟩|
     ⟨p0,p1,p2,p3,p4⟩
 · have hm : ∀ j, r' j = 3 ∨ r' j = 9 ∨ r' j = 15 ∨ r' j = 21 ∨ r' j = 27 := fun j => by
     have hp : oC (r' j) = 0 := by fin_cases j <;> assumption
     exact (hH (hr' j)).1 hp
   clear p0 p1 p2 p3 p4 hr' c0 c1 c2 c3 c4 c5 c6 hov
   have hbal0 : ∀ t < 5, (∑ j : Fin 5,
     (jT_ u1_ j (r' j) t + 2 * jT_ u3_ j (r' j) t)) = ∑ j : Fin 5,
     (jT_ u1_ j (r' j) 0 + 2 * jT_ u3_ j (r' j) 0) := fun t ht => by
     have hjv : ∀ j s, jT_ u1_ j (r' j) s + 2 * jT_ u3_ j (r' j) s = jT_ vF j (r' j) s :=
       fun j s => by dsimp only [jT_, vF]; split_ifs <;> ring1
     simp_rw [hjv]; rw [hv t ht, hv 0 (by omega)]
   rcases oM3 hm hbal0 with hc|⟨k, hk|hk⟩|⟨k, hk|hk|hk|hk⟩
   · rw [show r' = fun _ => r' 0 from funext hc]; exact g6c (r' 0)
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![3,9,21,27,15] from funext hk]; exact g52 _ ![2,5,0,7,6,1,4,3,9,8])
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![27,21,9,3,15] from funext hk]; exact g52 _ ![4,3,6,1,0,7,2,5,9,8])
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![3,9,15,15,9] from funext hk]; exact g52 _ ![2,6,0,8,5,4,1,9,3,7])
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![27,21,15,15,21] from funext hk]; exact g52 _ ![7,3,9,1,5,4,8,0,6,2])
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![3,3,15,21,15] from funext hk]; exact g52 _ ![5,2,1,7,6,0,4,3,9,8])
   · exact g_sh k (by rw [show shiftTuple k r' =
                       ![27,27,15,9,15] from funext hk]; exact g52 _ ![3,4,6,0,1,7,2,5,9,8])
 · have ht := lm5 (L0 := [3,9,15,21,27]) (L1 := [7,17]) (L2 := [13,23]) (L3 := [25]) (L4 :=
     [19,29])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 15 7 13 25 29 || v5B a b c d e 15 17 23 25 19)
     rfl (c0 p0) (c1 p1) (c2 p2) (c6 p3) (c3 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 15 7 13 25 29 ∨ V5 r' 15 17 23 25 19) with hs|hs
   · exact v5e hs ▸ g52 _ ![1,0,4,7,2,8,9,3,5,6]
   · exact v5e hs ▸ g52 _ ![1,0,4,6,2,8,3,9,5,7]
 · have ht := lm5 (L0 := [3,9,15,21,27]) (L1 := [7,17]) (L2 := [1,11]) (L3 := [1,11]) (L4 :=
     [7,17])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 3 7 11 11 7 || v5B a b c d e 9 7 1 1 7 ||
       v5B a b c d e 15 7 1 11 17 || v5B a b c d e 15 17 11 1 7 || v5B a b c d e 21 17 11 11 17 ||
       v5B a b c d e 27 17 1 1 17)
     rfl (c0 p0) (c1 p1) (c4 p2) (c4 p3) (c1 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 3 7 11 11 7 ∨ V5 r' 9 7 1 1 7 ∨ V5 r' 15 7 1 11 17 ∨ V5 r' 15 17 11 1 7 ∨
       V5 r' 21 17 11 11 17 ∨ V5 r' 27 17 1 1 17) with hs|hs|hs|hs|hs|hs
   · exact v5e hs ▸ gs2 0 ![3,7,11,11,7] (Or.inl f5)
   · exact v5e hs ▸ gs2 3 ![1,1,7,9,7] (Or.inl f5)
   · exact v5e hs ▸ g52 _ ![1,0,7,5,9,3,8,2,6,4]
   · exact v5e hs ▸ g52 _ ![1,0,7,5,9,3,8,2,6,4]
   · exact v5e hs ▸ gs2 0 ![9,13,19,19,13] (Or.inr f5)
   · exact v5e hs ▸ gs2 3 ![1,1,17,27,17] (Or.inl f5)
 · have ht := lm5 (L0 := [3,9,15,21,27]) (L1 := [19,29]) (L2 := [13,23]) (L3 := [1,11]) (L4 := [5])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 15 19 13 1 5 || v5B a b c d e 15 29 23 11 5)
     rfl (c0 p0) (c3 p1) (c2 p2) (c4 p3) (c5 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 15 19 13 1 5 ∨ V5 r' 15 29 23 11 5) with hs|hs
   · exact v5e hs ▸ g52 _ ![1,0,6,5,9,3,2,8,7,4]
   · exact v5e hs ▸ g52 _ ![1,0,6,5,8,3,2,9,4,7]
 · have ht := lm5 (L0 := [3,9,15,21,27]) (L1 := [19,29]) (L2 := [25]) (L3 := [13,23]) (L4 :=
     [7,17])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 15 19 25 23 17 || v5B a b c d e 15 29 25 13 7)
     rfl (c0 p0) (c3 p1) (c6 p2) (c2 p3) (c1 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 15 19 25 23 17 ∨ V5 r' 15 29 25 13 7) with hs|hs
   · exact v5e hs ▸ g52 _ ![1,0,4,6,2,8,3,9,5,7]
   · exact v5e hs ▸ g52 _ ![1,0,5,6,8,2,3,9,4,7]
 · have ht := lm5 (L0 := [3,9,15,21,27]) (L1 := [5]) (L2 := [1,11]) (L3 := [13,23]) (L4 := [19,29])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 15 5 1 13 19 || v5B a b c d e 15 5 11 23 29)
     rfl (c0 p0) (c5 p1) (c4 p2) (c2 p3) (c3 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 15 5 1 13 19 ∨ V5 r' 15 5 11 23 29) with hs|hs
   · exact v5e hs ▸ g52 _ ![1,0,7,4,3,9,8,2,6,5]
   · exact v5e hs ▸ g52 _ ![1,0,4,7,2,9,8,3,6,5]
 · have ht := lm5 (L0 := [7,17]) (L1 := [7,17]) (L2 := [7,17]) (L3 := [7,17]) (L4 := [7,17])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 7 7 7 7 7 || v5B a b c d e 17 17 17 17 17)
     rfl (c1 p0) (c1 p1) (c1 p2) (c1 p3) (c1 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 7 7 7 7 7 ∨ V5 r' 17 17 17 17 17) with hs|hs
   · exact CL hs
   · exact CL hs
 · have ht := lm5 (L0 := [7,17]) (L1 := [19,29]) (L2 := [19,29]) (L3 := [7,17]) (L4 := [5])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 7 19 29 17 5 || v5B a b c d e 17 29 19 7 5)
     rfl (c1 p0) (c3 p1) (c3 p2) (c1 p3) (c5 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 7 19 29 17 5 ∨ V5 r' 17 29 19 7 5) with hs|hs
   · exact v5e hs ▸ g55 _ 5 7 ![3,4,6,8,1,0,5,9,2,7]
   · exact v5e hs ▸ g55 _ 5 7 ![7,0,5,8,2,4,6,9,1,3]
 · have ht := lm5 (L0 := [19,29]) (L1 := [19,29]) (L2 := [19,29]) (L3 := [19,29]) (L4 := [19,29])
     (P := fun a b c d e =>
       !(ovB a b c d e) || v5B a b c d e 19 19 19 19 19 || v5B a b c d e 29 29 29 29 29)
     rfl (c3 p0) (c3 p1) (c3 p2) (c3 p3) (c3 p4)
   rcases (by simpa only [hov, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8,
               or_assoc] using ht :
     V5 r' 19 19 19 19 19 ∨ V5 r' 29 29 29 29 29) with hs|hs
   · exact CL hs
   · exact CL hs
 · have ht := lm5 (L0 := [5]) (L1 := [5]) (L2 := [5]) (L3 := [5]) (L4 := [5])
     (P := fun a b c d e => !(ovB a b c d e) || v5B a b c d e 5 5 5 5 5)
     rfl (c5 p0) (c5 p1) (c5 p2) (c5 p3) (c5 p4)
   exact CL (by simpa only [hov, Bool.not_true, Bool.false_or, n8] using ht)
private lemma jL : ∀ k, 1 ≤ k ∧ k ≤ 29 → k % 2 = 1 →
   oC (30 - k) = (if oC k = 1 then 2 else if oC k = 2 then 1 else if oC k = 3 then 4
     else if oC k = 4 then 3 else if oC k = 5 then 6 else if oC k = 6 then 5 else 0) := by
 intro k ⟨a, b⟩ ho
 have hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k =
   21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 := by omega
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
private def ok0Q (a b c d e : ℕ) : Bool :=
  let f0 (p q s t w : ℕ) : ℤ := (if p == 5 then 2 else if p == 6 then -2 else 0) +
    (if s == 1 then 1 else if s == 2 then -1 else 0) +
    (if t == 1 then 1 else if t == 2 then -1 else 0) +
    (if q == 3 then 1 else if q == 4 then -1 else 0) +
    (if w == 3 then 1 else if w == 4 then -1 else 0)
  let ok0 : Bool := (f0 a b c d e == 0) && (f0 b c d e a == 0) &&
    (f0 c d e a b == 0) && (f0 d e a b c == 0) && (f0 e a b c d == 0)
  !ok0 || v5B a b c d e 0 0 0 0 0 || v5B a b c d e 0 1 2 6 3 ||
  v5B a b c d e 0 1 4 4 1 || v5B a b c d e 0 3 2 4 5 || v5B a b c d e 0 3 6 2 1 ||
  v5B a b c d e 0 5 4 2 3
private def ok7L : List ℕ := [0, 1, 2, 3, 4, 5, 6]
private def ok3L : List ℕ := [1, 3, 5]
private lemma ok0Q_a {a b c d e : ℕ} (h0 : a ∈ ([0] : List ℕ)) (h1 : b ∈ ([0, 1] : List ℕ))
    (h2 : c ∈ ok7L) (h3 : d ∈ ok7L) (h4 : e ∈ ok7L) :
    ok0Q a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private lemma ok0Q_b {a b c d e : ℕ} (h0 : a ∈ ([0] : List ℕ)) (h1 : b ∈ ([3, 5] : List ℕ))
    (h2 : c ∈ ok7L) (h3 : d ∈ ok7L) (h4 : e ∈ ok7L) :
    ok0Q a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private def ok3Q (a b c d e : ℕ) : Bool :=
  let f (p q s t w : ℕ) : ℤ := (if p == 5 then 2 else 0) + (if s == 1 then 1 else 0) +
    (if t == 1 then 1 else 0) + (if q == 3 then 1 else 0) + (if w == 3 then 1 else 0)
  !((f a b c d e == 2) && (f b c d e a == 2) && (f c d e a b == 2) && (f d e a b c == 2) &&
    (f e a b c d == 2)) || v5B a b c d e 1 1 1 1 1 || v5B a b c d e 3 3 3 3 3 ||
  v5B a b c d e 5 5 5 5 5 || v5B a b c d e 1 3 3 1 5 || v5B b c d e a 1 3 3 1 5 ||
  v5B c d e a b 1 3 3 1 5 || v5B d e a b c 1 3 3 1 5 || v5B e a b c d 1 3 3 1 5
private lemma ok0_aE {a b c d e : ℕ} (h0 : a ∈ ok3L) (h1 : b ∈ ok3L) (h2 : c ∈ ok3L)
    (h3 : d ∈ ok3L) (h4 : e ∈ ok3L) : ok3Q a b c d e = true := lm5 rfl h0 h1 h2 h3 h4
private lemma oBal {r : Fin 5 → ℕ}
   (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 1)
   (hu1 : ∀ t < 5, (∑ j : Fin 5, jT_ u1_ j (r j) t) = ∑ j : Fin 5, jT_ u1_ j (r j) 0)
   (hu3 : ∀ t < 5, (∑ j : Fin 5, jT_ u3_ j (r j) t) = ∑ j : Fin 5, jT_ u3_ j (r j) 0) :
   G60 r := by
 let cl : ℕ → ℕ := oC
 let vF : ℕ → ℤ := fun a => u1_ a + 2 * u3_ a
 have dT : ∀ r' : Fin 5 → ℕ, (∀ j, 1 ≤ r' j ∧ r' j ≤ 29 ∧ r' j % 2 = 1) →
     (∀ t < 5, (∑ j : Fin 5, jT_ u1_ j (r' j) t) = ∑ j : Fin 5, jT_ u1_ j (r' j) 0) →
     (∀ t < 5, (∑ j : Fin 5, jT_ u3_ j (r' j) t) = ∑ j : Fin 5, jT_ u3_ j (r' j) 0) →
     ∀ t < 5, (∑ j : Fin 5, jT_ vF j (r' j) t) = 0 := fun r' hr' b1 b3 t ht => by
   have hvc : ∀ j s, jT_ vF j (r' j) s =
       jT_ u1_ j (r' j) s + 2 * jT_ u3_ j (r' j) s := fun j s => by
     dsimp only [jT_, vF]; split_ifs <;> ring1
   have hveq : ∀ s < 5, (∑ j : Fin 5, jT_ vF j (r' j) s) =
       ∑ j : Fin 5, jT_ vF j (r' j) 0 := fun s hs => by
     simp_rw [hvc, sum_add_distrib, ← mul_sum, b1 s hs, b3 s hs]
   have hj0 : ∀ j : Fin 5, (∑ s ∈ range 5, jT_ vF j (r' j) s) = 0 := fun j => by
     obtain ⟨k1, k2, ko⟩ := hr' j; set k := r' j; clear_value k
     dsimp only [jT_]; rw [sum_add_distrib, sum_ite_eq, sum_ite_eq,
       if_pos (mem_range.mpr (mod_lt _ (by norm_num))),
       if_pos (mem_range.mpr (mod_lt _ (by norm_num)))]
     interval_cases k <;> first | omega | norm_num [vF, u1_, u3_]
   have fO : (∑ s ∈ range 5, ∑ j : Fin 5, jT_ vF j (r' j) s) = 0 := by
     rw [sum_comm]; simp [hj0]
   rw [sum_congr rfl (fun s hs => hveq s (mem_range.mp hs)),
     sum_const, Finset.card_range, nsmul_eq_mul] at fO
   rw [hveq t ht]; omega
 have h10 : ∃ (comp : Bool) (s : Fin 5),
     let r' : Fin 5 → ℕ := shiftTuple s (if comp then (fun j => 30 - r j) else r)
     cl (r' 0) = 0 ∧ cl (r' 1) = 0 ∧ cl (r' 2) = 0 ∧ cl (r' 3) = 0 ∧ cl (r' 4) = 0 ∨
     cl (r' 0) = 0 ∧ cl (r' 1) = 1 ∧ cl (r' 2) = 2 ∧ cl (r' 3) = 6 ∧ cl (r' 4) = 3 ∨
     cl (r' 0) = 0 ∧ cl (r' 1) = 1 ∧ cl (r' 2) = 4 ∧ cl (r' 3) = 4 ∧ cl (r' 4) = 1 ∨
     cl (r' 0) = 0 ∧ cl (r' 1) = 3 ∧ cl (r' 2) = 2 ∧ cl (r' 3) = 4 ∧ cl (r' 4) = 5 ∨
     cl (r' 0) = 0 ∧ cl (r' 1) = 3 ∧ cl (r' 2) = 6 ∧ cl (r' 3) = 2 ∧ cl (r' 4) = 1 ∨
     cl (r' 0) = 0 ∧ cl (r' 1) = 5 ∧ cl (r' 2) = 4 ∧ cl (r' 3) = 2 ∧ cl (r' 4) = 3 ∨
     cl (r' 0) = 1 ∧ cl (r' 1) = 1 ∧ cl (r' 2) = 1 ∧ cl (r' 3) = 1 ∧ cl (r' 4) = 1 ∨
     cl (r' 0) = 1 ∧ cl (r' 1) = 3 ∧ cl (r' 2) = 3 ∧ cl (r' 3) = 1 ∧ cl (r' 4) = 5 ∨
     cl (r' 0) = 3 ∧ cl (r' 1) = 3 ∧ cl (r' 2) = 3 ∧ cl (r' 3) = 3 ∧ cl (r' 4) = 3 ∨
     cl (r' 0) = 5 ∧ cl (r' 1) = 5 ∧ cl (r' 2) = 5 ∧ cl (r' 3) = 5 ∧ cl (r' 4) = 5 := by
   let uz : ℕ → ℤ := fun c => if c = 5 then 2 else if c = 6 then -2 else 0
   let ux : ℕ → ℤ := fun c => if c = 1 then 1 else if c = 2 then -1 else 0
   let uy : ℕ → ℤ := fun c => if c = 3 then 1 else if c = 4 then -1 else 0
   have hcv : ∀ j t, t < 5 → jT_ u1_ j (r j) t = (if t = (2 * j.val) % 5 then uz (cl (r j))
        else if t = (2 * j.val + 1) % 5 ∨ t = (2 * j.val + 4) % 5 then ux (cl (r j))
        else uy (cl (r j))) := fun j t ht => by
     obtain ⟨k1, k2, ko⟩ := hr j; rw [ou1t j ⟨k1, k2⟩ t ht]
     have hne : (2 * j.val + 1) % 5 ≠ (2 * j.val + 4) % 5 ∧ (2 * j.val + 2) % 5 ≠ (2 * j.val +
       3) % 5 ∧ (2 * j.val) % 5 ≠ (2 * j.val + 1) % 5 ∧ (2 * j.val) % 5 ≠ (2 * j.val + 4) % 5 ∧
       (2 * j.val) % 5 ≠ (2 * j.val + 2) % 5 ∧ (2 * j.val) % 5 ≠ (2 * j.val + 3) % 5 ∧
       (2 * j.val + 1) % 5 ≠ (2 * j.val + 2) % 5 ∧ (2 * j.val + 1) % 5 ≠ (2 * j.val + 3) % 5 ∧
       (2 * j.val + 4) % 5 ≠ (2 * j.val + 2) % 5 ∧ (2 * j.val + 4) % 5 ≠ (2 * j.val + 3) % 5 :=
         by omega
     have h5 : t = (2 * j.val) % 5 ∨ t = (2 * j.val + 1) % 5 ∨ t = (2 * j.val + 2) % 5 ∨
       t = (2 * j.val + 3) % 5 ∨ t = (2 * j.val + 4) % 5 := by omega
     have hkm : (r j = 5) ∨ (r j = 25) ∨ (r j = 7 ∨ r j = 17) ∨ (r j = 13 ∨ r j = 23) ∨ (r j = 19 ∨
       r j = 29) ∨ (r j = 1 ∨ r j = 11) ∨ (r j = 3 ∨ r j = 9 ∨ r j = 15 ∨ r j = 21 ∨ r j = 27) :=
       by omega
     set k := r j; clear_value k; clear hr k1 k2 ko; dsimp only [cl, oC, uz, ux, uy]
     rcases hkm with rfl|rfl|(rfl|rfl)|(rfl|rfl)|(rfl|rfl)|(rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)
     all_goals norm_num only [or_self, or_true, true_or, if_true, if_false, ite_self]
     all_goals first | rfl|(split_ifs <;> omega)
   let cp : ℕ → ℕ := fun c => if c = 1 then 2 else if c = 2 then 1 else if c = 3 then 4
     else if c = 4 then 3 else if c = 5 then 6 else if c = 6 then 5 else 0
   have BD : ∀ j, cl (r j) < 7 := fun j => by dsimp only [cl, oC]; split_ifs <;> norm_num
   have jG : ∀ j, cl (30 - r j) = cp (cl (r j)) := fun j => by
     dsimp only [cl]; exact jL _ ⟨(hr j).1, (hr j).2.1⟩ (hr j).2.2
   have cB : ∀ c < 7, cp c < 7 ∧ uz (cp c) = -uz c ∧ ux (cp c) = -ux c ∧ uy (cp c) = -uy c :=
     fun c hc => by interval_cases c <;> norm_num [cp, uz, ux, uy]
   let Lf : (Fin 5 → ℕ) → Fin 5 → ℤ := fun u m =>
     uz (u m) + ux (u (m + 2)) + ux (u (m + 3)) + uy (u (m + 1)) + uy (u (m + 4))
   set L : ℤ := ∑ j : Fin 5, jT_ u1_ j (r j) 0
   have hLu : ∀ m : Fin 5, Lf (fun j => cl (r j)) m = L := fun m => by
     refine (?_ : _ = ∑ j : Fin 5, jT_ u1_ j (r j) ((2 * m.val) % 5)).trans
       (hu1 _ (mod_lt _ (by norm_num)))
     simp_rw [hcv _ _ (mod_lt _ (by norm_num)), sum_univ_five]
     rcases (by fin_cases m <;>
                 simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl|rfl|rfl|rfl|rfl <;>
       (dsimp only [Lf, isValue, reduceAdd]; norm_num; ring1)
   have aE : ∀ u : Fin 5 → ℕ, (∀ j, u j < 7) → (∀ m, Lf u m = 2) → ∃ s : Fin 5,
       (u (0 + s) = 1 ∧ u (1 + s) = 1 ∧ u (2 + s) = 1 ∧ u (3 + s) = 1 ∧ u (4 + s) = 1) ∨
       (u (0 + s) = 1 ∧ u (1 + s) = 3 ∧ u (2 + s) = 3 ∧ u (3 + s) = 1 ∧ u (4 + s) = 5) ∨
       (u (0 + s) = 3 ∧ u (1 + s) = 3 ∧ u (2 + s) = 3 ∧ u (3 + s) = 3 ∧ u (4 + s) = 3) ∨
       (u (0 + s) = 5 ∧ u (1 + s) = 5 ∧ u (2 + s) = 5 ∧ u (3 + s) = 5 ∧ u (4 + s) = 5) := by
     intro u hu hL
     have h5 : 10 = ∑ j : Fin 5, (uz (u j) + 2 * ux (u j) + 2 * uy (u j)) := by
       have := hL 0; have := hL 1; have := hL 2; have := hL 3; have := hL 4
       simp only [sum_univ_five, Lf, isValue, reduceAdd] at *; linarith
     have hw : ∀ j, uz (u j) + 2 * ux (u j) + 2 * uy (u j) ≤ 2 := fun j => by
       have := hu j; interval_cases (u j) <;> norm_num [uz, ux, uy]
     have h135 : ∀ j, u j = 1 ∨ u j = 3 ∨ u j = 5 := fun j => by
       have hj : uz (u j) + 2 * ux (u j) + 2 * uy (u j) = 2 := by
         simp only [sum_univ_five] at h5
         have := hw 0; have := hw 1; have := hw 2; have := hw 3; have := hw 4
         rcases (by fin_cases j <;>
                     simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;>
           omega
       have h7 := hu j; clear h5 hw hL hu; interval_cases (u j) <;> simp [uz, ux, uy] at hj ⊢
     have m3 : ∀ j, u j ∈ ([1, 3, 5] : List ℕ) := fun j => by rcases h135 j with e|e|e <;> simp [e]
     let ok (a b c d e : ℕ) : Bool :=
       let f (p q s t w : ℕ) : ℤ := (if p == 5 then 2 else 0) + (if s == 1 then 1 else 0) +
         (if t == 1 then 1 else 0) + (if q == 3 then 1 else 0) + (if w == 3 then 1 else 0)
       (f a b c d e == 2) && (f b c d e a == 2) && (f c d e a b == 2) && (f d e a b c == 2) && (f
         e a b c d == 2)
     have hok : ok (u 0) (u 1) (u 2) (u 3) (u 4) = true := by
       have cu : ∀ j, (if u j == 5 then (2:ℤ) else 0) = uz (u j) ∧
           (if u j == 1 then (1:ℤ) else 0) = ux (u j) ∧ (if u j == 3 then (1:ℤ) else 0) =
             uy (u j) :=
         fun j => by rcases h135 j with e|e|e <;> simp [e, uz, ux, uy]
       have fL : ∀ a b c d e : Fin 5,
         (if u a == 5 then (2:ℤ) else 0) + (if u c == 1 then 1 else 0) +
           (if u d == 1 then 1 else 0) + (if u b == 3 then 1 else 0) +
             (if u e == 3 then 1 else 0) =
           uz (u a) + ux (u c) + ux (u d) + uy (u b) + uy (u e) :=
         fun a b c d e => by rw [(cu a).1, (cu c).2.1, (cu d).2.1, (cu b).2.2, (cu e).2.2]
       dsimp only [ok]; rw [fL, fL, fL, fL, fL]
       simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]; exact ⟨hL 0, hL 1, hL 2, hL 3, hL 4⟩
     have ht := ok0_aE (m3 0) (m3 1) (m3 2) (m3 3) (m3 4)
     change (!(ok (u 0) (u 1) (u 2) (u 3) (u 4)) || _ || _ || _ || _ || _ || _ || _ || _) = true
       at ht
     simp only [hok, Bool.not_true, Bool.false_or, Bool.or_eq_true, or_assoc] at ht
     rcases ht with h|h|h|h|h|h|h|h
     · exact ⟨0, Or.inl (by simpa only [add_zero] using n8.mp h)⟩
     · exact ⟨0, Or.inr (Or.inr (Or.inl (by simpa only [add_zero] using n8.mp h)))⟩
     · exact ⟨0, Or.inr (Or.inr (Or.inr (by simpa only [add_zero] using n8.mp h)))⟩
     · exact ⟨0, Or.inr (Or.inl (n8 (r := fun j => u (j + 0)).mp h))⟩
     · exact ⟨1, Or.inr (Or.inl (n8 (r := fun j => u (j + 1)).mp h))⟩
     · exact ⟨2, Or.inr (Or.inl (n8 (r := fun j => u (j + 2)).mp h))⟩
     · exact ⟨3, Or.inr (Or.inl (n8 (r := fun j => u (j + 3)).mp h))⟩
     · exact ⟨4, Or.inr (Or.inl (n8 (r := fun j => u (j + 4)).mp h))⟩
   have kT : ∀ u : Fin 5 → ℕ, (∀ j, u j < 7) → u 0 = 0 →
       (u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 3 ∨ u 1 = 5) → (∀ m, Lf u m = 0) →
       (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0) ∨
       (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 2 ∧ u 3 = 6 ∧ u 4 = 3) ∨
       (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 4 ∧ u 3 = 4 ∧ u 4 = 1) ∨
       (u 0 = 0 ∧ u 1 = 3 ∧ u 2 = 2 ∧ u 3 = 4 ∧ u 4 = 5) ∨
       (u 0 = 0 ∧ u 1 = 3 ∧ u 2 = 6 ∧ u 3 = 2 ∧ u 4 = 1) ∨
       (u 0 = 0 ∧ u 1 = 5 ∧ u 2 = 4 ∧ u 3 = 2 ∧ u 4 = 3) := by
     intro u hu e0 h1 hL; clear aE hLu cB jG BD hcv hr hu1 hu3
     let f0 (p q s t w : ℕ) : ℤ := (if p == 5 then 2 else if p == 6 then -2 else 0) +
       (if s == 1 then 1 else if s == 2 then -1 else 0) +
         (if t == 1 then 1 else if t == 2 then -1 else 0) +
       (if q == 3 then 1 else if q == 4 then -1 else 0) +
         (if w == 3 then 1 else if w == 4 then -1 else 0)
     let ok0 (a b c d e : ℕ) : Bool := (f0 a b c d e == 0) && (f0 b c d e a == 0) &&
       (f0 c d e a b == 0) && (f0 d e a b c == 0) && (f0 e a b c d == 0)
     have hok : ok0 (u 0) (u 1) (u 2) (u 3) (u 4) = true := by
       have cu : ∀ j, f0 (u j) (u (j+1)) (u (j+2)) (u (j+3)) (u (j+4)) = Lf u j := fun j => by
         have cz : ∀ i, (if u i == 5 then (2:ℤ) else if u i == 6 then -2 else 0) = uz (u i) :=
           fun i => by have := hu i; clear hL hu; interval_cases (u i) <;> rfl
         have cx : ∀ i, (if u i == 1 then (1:ℤ) else if u i == 2 then -1 else 0) = ux (u i) :=
           fun i => by have := hu i; clear hL hu cz; interval_cases (u i) <;> rfl
         have cy : ∀ i, (if u i == 3 then (1:ℤ) else if u i == 4 then -1 else 0) = uy (u i) :=
           fun i => by have := hu i; clear hL hu cz cx; interval_cases (u i) <;> rfl
         dsimp only [f0, Lf]; rw [cz, cx, cx, cy, cy]
       dsimp only [ok0]; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]
       exact ⟨(cu 0).trans (hL 0), (cu 1).trans (hL 1), (cu 2).trans (hL 2), (cu 3).trans (hL 3),
         (cu 4).trans (hL 4)⟩
     have m7 : ∀ j, u j ∈ ([0,1,2,3,4,5,6] : List ℕ) :=
       fun j => by have := hu j; clear hL hok hu; interval_cases (u j) <;> simp
     have ht : ok0Q (u 0) (u 1) (u 2) (u 3) (u 4) = true := by
       have m0 := List.mem_singleton.mpr e0
       rcases h1 with e | e | e | e
       · exact ok0Q_a m0 (by simp [e]) (m7 2) (m7 3) (m7 4)
       · exact ok0Q_a m0 (by simp [e]) (m7 2) (m7 3) (m7 4)
       · exact ok0Q_b m0 (by simp [e]) (m7 2) (m7 3) (m7 4)
       · exact ok0Q_b m0 (by simp [e]) (m7 2) (m7 3) (m7 4)
     change (!(ok0 (u 0) (u 1) (u 2) (u 3) (u 4)) || _ || _ || _ || _ || _ || _) = true at ht
     simpa only [hok, Bool.not_true, Bool.false_or, Bool.or_eq_true, n8, V5,
       or_assoc] using ht
   have hwb : ∀ j, ∃ w : ℤ, uz (cl (r j)) + 2 * ux (cl (r j)) + 2 * uy (cl (r j)) = 2 * w ∧
       -1 ≤ w ∧ w ≤ 1 ∧ (w = 0 ↔ cl (r j) = 0) := fun j => by
     have := BD j; clear kT aE hLu cB jG hcv hr hu1 hu3; interval_cases (cl (r j))
     · exact ⟨0, by norm_num [uz, ux, uy]⟩
     · exact ⟨1, by norm_num [uz, ux, uy]⟩
     · exact ⟨-1, by norm_num [uz, ux, uy]⟩
     · exact ⟨1, by norm_num [uz, ux, uy]⟩
     · exact ⟨-1, by norm_num [uz, ux, uy]⟩
     · exact ⟨1, by norm_num [uz, ux, uy]⟩
     · exact ⟨-1, by norm_num [uz, ux, uy]⟩
   obtain ⟨w0, g0, bw0⟩ := hwb 0; obtain ⟨w1, g1, bw1⟩ := hwb 1; obtain ⟨w2, g2, bw2⟩ := hwb 2
   obtain ⟨w3, g3, bw3⟩ := hwb 3; obtain ⟨w4, g4, bw4⟩ := hwb 4
   have aM : 5 * L = 2 * (w0 + w1 + w2 + w3 + w4) := by
     have := hLu 0; have := hLu 1; have := hLu 2; have := hLu 3; have := hLu 4
     simp only [Lf, isValue, reduceAdd] at *; linarith
   rcases (by omega : L = 2 ∨ L = -2 ∨ L = 0) with hL2|hLm2|hL0
   · obtain ⟨s, hs⟩ := aE _ BD (fun m => (hLu m).trans hL2)
     refine ⟨false, s, ?_⟩; simp only [shiftTuple, false_eq_true, ↓reduceIte]
     simp only [zero_add] at hs ⊢
     rcases hs with h|h|h|h <;> simp only [h, and_self, or_true, true_or]
   · obtain ⟨s, hs⟩ := aE (fun j => cp (cl (r j))) (fun j => (cB _ (BD j)).1) (fun m => by
       have hm := (hLu m).trans hLm2; dsimp only [Lf] at hm ⊢
       simp only [(cB _ (BD _)).2.1, (cB _ (BD _)).2.2.1, (cB _ (BD _)).2.2.2]; linarith)
     refine ⟨true, s, ?_⟩; simp only [shiftTuple, ↓reduceIte, jG]
     simp only [zero_add] at hs ⊢
     rcases hs with h|h|h|h <;> simp only [h, and_self, or_true, true_or]
   · obtain ⟨s, hs0⟩ : ∃ s : Fin 5, cl (r s) = 0 := by
       rcases (by omega : w0 = 0 ∨ w1 = 0 ∨ w2 = 0 ∨ w3 = 0 ∨ w4 = 0) with h|h|h|h|h
       · exact ⟨0, bw0.2.2.mp h⟩
       · exact ⟨1, bw1.2.2.mp h⟩
       · exact ⟨2, bw2.2.2.mp h⟩
       · exact ⟨3, bw3.2.2.mp h⟩
       · exact ⟨4, bw4.2.2.mp h⟩
     have h1c : (cl (r (1 + s)) = 0 ∨ cl (r (1 + s)) = 1 ∨ cl (r (1 + s)) = 3 ∨
         cl (r (1 + s)) = 5) ∨ (cp (cl (r (1 + s))) = 1 ∨ cp (cl (r (1 + s))) = 3 ∨
         cp (cl (r (1 + s))) = 5) := by
       have := BD (1 + s); interval_cases (cl (r (1 + s))) <;> simp [cp]
     rcases h1c with h1p|h1n
     · have hz := kT (fun j => cl (r (j + s))) (fun j => BD _) (by simpa using hs0) h1p
         (fun m => by simpa only [Lf, add_right_comm _ _ s] using (hLu (m + s)).trans hL0)
       refine ⟨false, s, ?_⟩; simp only [shiftTuple, false_eq_true, ↓reduceIte]
       simp only [zero_add] at hz ⊢
       rcases hz with h|h|h|h|h|h <;> simp only [h, and_self, or_true, true_or]
     · have hz := kT (fun j => cp (cl (r (j + s)))) (fun j => (cB _ (BD _)).1)
         (by simp [hs0, cp]) (Or.inr h1n) (fun m => by
           have hm := (hLu (m + s)).trans hL0; dsimp only [Lf] at hm ⊢
           simp only [add_right_comm _ _ s, (cB _ (BD _)).2.1,
             (cB _ (BD _)).2.2.1, (cB _ (BD _)).2.2.2]; linarith)
       refine ⟨true, s, ?_⟩; simp only [shiftTuple, ↓reduceIte, jG]
       simp only [zero_add] at hz ⊢
       rcases hz with h|h|h|h|h|h <;> simp only [h, and_self, or_true, true_or]
 have cE : ∀ (f : ℕ → ℤ) (r₀ : Fin 5 → ℕ) (s : Fin 5),
     (∀ t < 5, (∑ j : Fin 5, jT_ f j (r₀ j) t) = ∑ j : Fin 5, jT_ f j (r₀ j) 0) →
     ∀ t < 5, (∑ j : Fin 5, jT_ f j (shiftTuple s r₀ j) t) =
       ∑ j : Fin 5, jT_ f j (shiftTuple s r₀ j) 0 := fun f r₀ s hb t ht => by
   have hq : ∀ u < 5, (∑ j : Fin 5, jT_ f j (shiftTuple s r₀ j) u) =
       ∑ j : Fin 5, jT_ f j (r₀ j) ((u + 2 * s.val) % 5) := fun u hu => by
     conv_lhs => rw [← mod_eq_of_lt hu]
     have h1 : ∀ j : Fin 5, jT_ f j (shiftTuple s r₀ j) (u % 5) =
         jT_ f (j + s) (r₀ (j + s)) ((u + 2 * s.val) % 5) := fun j => by
       simpa [shiftTuple] using (ze f s (j + s) (r₀ (j + s)) u).symm
     simp_rw [h1]
     exact Equiv.sum_comp (addRight s) (fun i => jT_ f i (r₀ i) ((u + 2 * s.val) % 5))
   rw [hq t ht, hq 0 (by norm_num), hb _ (mod_lt _ (by norm_num)), hb _ (mod_lt _ (by norm_num))]
 have fI : ∀ f, f = u1_ ∨ f = u3_ → ∀ j k, 1 ≤ k ∧ k ≤ 29 → ∀ t,
     jT_ f j (30 - k) t = -jT_ f j k t := fun f hf j k ⟨k1, k2⟩ t => by
   have hfn : ∀ a, f (a + 6) = -f a := fun a => by
     rcases hf with rfl|rfl <;> (dsimp only [u1_, u3_]; split_ifs <;> omega)
   have h12 : ∀ a b, a % 12 = (b + 6) % 12 → f a = -f b := fun a b hm => by
     have hp : ∀ x q, f (x + 12 * q) = f x := fun x q => by
       induction q with
       | zero => simp
       | succ q ih =>
         rw [show x + 12 * (q + 1) = (x + 12 * q + 6) + 6 by ring1, hfn, hfn, neg_neg, ih]
     rw [← mod_add_div a 12, hp, hm, ← hp ((b + 6) % 12) ((b + 6) / 12), mod_add_div, hfn]
   dsimp only [jT_]
   rw [show (2 * j.val + 3 * (30 - k)) % 5 = (2 * j.val + 3 * (60 - k)) % 5 by omega,
     show (2 * j.val + 3 * (60 - (30 - k))) % 5 = (2 * j.val + 3 * k) % 5 by omega,
     h12 (5 * (30 - k)) (5 * (60 - k)) (by omega),
     h12 (5 * (60 - (30 - k))) (5 * k) (by omega)]; split_ifs <;> ring1
 rcases h10 with ⟨comp, s, hpat⟩
 cases comp
 · simp only [false_eq_true, ↓reduceIte] at hpat
   have hr' : ∀ j, 1 ≤ shiftTuple s r j ∧ shiftTuple s r j ≤ 29 ∧ shiftTuple s r j % 2 = 1 :=
     fun j => hr (j + s)
   exact g_sh s (hJ _ hr' (dT _ hr' (cE u1_ r s hu1) (cE u3_ r s hu3)) hpat)
 · simp only [↓reduceIte] at hpat
   apply g_cp (fun j => ⟨(hr j).1, (hr j).2.1⟩)
   set rc : Fin 5 → ℕ := fun j => 30 - r j
   have hrc : ∀ j, 1 ≤ rc j ∧ rc j ≤ 29 ∧ rc j % 2 = 1 := fun j => by
     have := hr j; dsimp only [rc]; omega
   have hu1c : ∀ t < 5, (∑ j : Fin 5, jT_ u1_ j (rc j) t) =
       ∑ j : Fin 5, jT_ u1_ j (rc j) 0 := fun t ht => by
     rw [sum_congr rfl fun j _ => fI u1_ (Or.inl rfl) j (r j) ⟨(hr j).1, (hr j).2.1⟩ t,
       sum_congr rfl fun j _ => fI u1_ (Or.inl rfl) j (r j) ⟨(hr j).1, (hr j).2.1⟩ 0,
       sum_neg_distrib, sum_neg_distrib, hu1 t ht]
   have hu3c : ∀ t < 5, (∑ j : Fin 5, jT_ u3_ j (rc j) t) =
       ∑ j : Fin 5, jT_ u3_ j (rc j) 0 := fun t ht => by
     rw [sum_congr rfl fun j _ => fI u3_ (Or.inr rfl) j (r j) ⟨(hr j).1, (hr j).2.1⟩ t,
       sum_congr rfl fun j _ => fI u3_ (Or.inr rfl) j (r j) ⟨(hr j).1, (hr j).2.1⟩ 0,
       sum_neg_distrib, sum_neg_distrib, hu3 t ht]
   have hr' : ∀ j, 1 ≤ shiftTuple s rc j ∧ shiftTuple s rc j ≤ 29 ∧ shiftTuple s rc j % 2 = 1 :=
     fun j => hrc (j + s)
   exact g_sh s (hJ _ hr' (dT _ hr' (cE u1_ rc s hu1c) (cE u3_ rc s hu3c)) hpat)
private lemma mu60_classify {r : Fin 5 → ℕ} (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 29)
   (hsum : ∑ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x = 0) : G60 r := by
 have hfc := exp60_fiber_coords hr hsum
 have gN : ∀ f ∈ ([u0_, u1_, u2_, u3_] : List (ℕ → ℤ)), ∀ a, f (a + 12) = f a := by
   simp only [List.mem_cons, not_mem_nil, or_false]
   rintro f (rfl|rfl|rfl|rfl) a <;> simp [u0_, u1_, u2_, u3_, add_mod_right]
 have hjb : ∀ f ∈ ([u0_, u1_, u2_, u3_] : List (ℕ → ℤ)), ∀ t < 5,
     (∑ j : Fin 5, jT_ f j (r j) t) = ∑ j : Fin 5, jT_ f j (r j) 0 := fun f hf t ht => by
   rw [← fejC hr (gN f hf) t, ← fejC hr (gN f hf) 0]; exact hfc f hf t ht
 have hmain : ∀ r' : Fin 5 → ℕ, (∀ j, 1 ≤ r' j ∧ r' j ≤ 29) →
     (univ.filter (fun j : Fin 5 => r' j % 2 = 1)).card ≤ 2 →
     (∀ f ∈ ([u0_, u1_, u2_, u3_] : List (ℕ → ℤ)), ∀ t < 5,
       (∑ j : Fin 5, jT_ f j (r' j) t) = ∑ j : Fin 5, jT_ f j (r' j) 0) →
     G60 r' := fun r' hr' gV hb => by
   obtain ⟨j1, j2, hev⟩ : ∃ j1 j2 : Fin 5, ∀ j, j ≠ j1 → j ≠ j2 → r' j % 2 = 0 := by
     by_cases hex : ∃ j1 : Fin 5, r' j1 % 2 = 1
     · obtain ⟨j1, hj₁⟩ := hex
       by_cases hex2 : ∃ j2 : Fin 5, j2 ≠ j1 ∧ r' j2 % 2 = 1
       · obtain ⟨j2, hne, hj2⟩ := hex2
         refine ⟨j1, j2, fun j n1 n2 => ?_⟩
         by_contra ho
         have h3 : 3 ≤ (univ.filter (fun i : Fin 5 => r' i % 2 = 1)).card := by
           have aB : ({j, j1, j2} : Finset (Fin 5)) ⊆
               univ.filter (fun i : Fin 5 => r' i % 2 = 1) := by
             intro x hx
             simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hx ⊢
             rcases hx with rfl|rfl|rfl <;> omega
           have := card_le_card aB; rw [card_insert_of_notMem (by simp [n1, n2]),
             card_pair hne.symm] at this; exact this
         omega
       · exact ⟨j1, j1, fun j n1 _ => by by_contra ho; exact hex2 ⟨j, n1, by omega⟩⟩
     · exact ⟨0, 0, fun j _ _ => by by_contra ho; exact hex ⟨j, by omega⟩⟩
   have h15 := ol15 hr' (hb u1_ (by simp)) (hb u3_ (by simp)) hev
   have hr15 : ∀ j, r' j = 15 ∨ (1 ≤ r' j ∧ r' j ≤ 29 ∧ r' j % 2 = 0) := fun j => by
     by_cases h1 : j = j1
     · subst h1; by_cases ho : r' j % 2 = 1; · exact Or.inl (h15.1 ho)
       · exact Or.inr ⟨(hr' j).1, (hr' j).2, by omega⟩
     · by_cases h2 : j = j2
       · subst h2; by_cases ho : r' j % 2 = 1; · exact Or.inl (h15.2 ho)
         · exact Or.inr ⟨(hr' j).1, (hr' j).2, by omega⟩
       · exact Or.inr ⟨(hr' j).1, (hr' j).2, hev j h1 h2⟩
   exact eBal hr15 (le_trans (card_le_card fun j hj => by
     simp only [mem_filter, mem_univ, true_and] at hj ⊢; rw [hj]) gV) (hb u0_
       (by simp)) (hb u2_ (by simp))
 by_cases gV : (univ.filter (fun j : Fin 5 => r j % 2 = 1)).card ≤ 2
 · exact hmain r hr gV hjb
 · set rev : Fin 5 → ℕ := fun j => if r j % 2 = 0 then r j else 15
   have gI : ∀ j, rev j = 15 ∨ (1 ≤ rev j ∧ rev j ≤ 29 ∧ rev j % 2 = 0) := fun j => by
     dsimp only [rev]; split_ifs with h
     · exact Or.inr ⟨(hr j).1, (hr j).2, h⟩
     · exact Or.inl rfl
   have pD : 3 ≤ (univ.filter (fun j : Fin 5 => rev j = 15)).card :=
     le_trans (by omega : 3 ≤ (univ.filter (fun j : Fin 5 => r j % 2 =
                   1)).card) (card_le_card fun j hj => by
       have ho : r j % 2 = 1 := (mem_filter.mp hj).2
       exact mem_filter.mpr ⟨mem_univ _, if_neg (by omega)⟩)
   have kV : ∀ j t, jT_ u0_ j (rev j) t = jT_ u0_ j (r j) t ∧
       jT_ u2_ j (rev j) t = jT_ u2_ j (r j) t := fun j t => by
     dsimp only [rev]; split_ifs with h
     · exact ⟨rfl, rfl⟩
     · have ho : r j % 2 = 1 := by omega
       rw [((g9 j (by norm_num) t).1 (by norm_num)).1,
           ((g9 j (by norm_num) t).1 (by norm_num)).2,
           ((g9 j (hr j) t).1 ho).1, ((g9 j (hr j) t).1 ho).2]
       exact ⟨rfl, rfl⟩
   have kU : ∀ t < 5, (∑ j : Fin 5, jT_ u2_ j (rev j) t) = 0 := fun t ht => by
     simp_rw [(kV _ _).2]; have fO : (∑ s ∈ range 5, ∑ j : Fin 5, jT_ u2_ j (r j) s) = 0 := by
       rw [sum_comm]; simp [zk _ (hr _)]
     rw [sum_congr rfl (fun s hs => hjb u2_ (by simp) s (mem_range.mp hs)),
       sum_const, Finset.card_range, nsmul_eq_mul] at fO
     rw [hjb u2_ (by simp) t ht]; omega
   have hu0_b : ∀ t < 5, (∑ j : Fin 5, jT_ u0_ j (rev j) t) =
       ∑ j : Fin 5, jT_ u0_ j (rev j) 0 := fun t ht => by
     simp_rw [(kV _ _).1]; exact hjb u0_ (by simp) t ht
   have aT := el15 gI pD hu0_b (fun t ht => (kU t ht).trans (kU 0 (by omega)).symm)
   have jO : ∀ j, 1 ≤ r j ∧ r j ≤ 29 ∧ r j % 2 = 1 := fun j => by
     refine ⟨(hr j).1, (hr j).2, ?_⟩
     have h15j := aT j; dsimp only [rev] at h15j
     by_cases he : r j % 2 = 0
     · rw [if_pos he] at h15j; omega
     · omega
   exact oBal jO (hjb u1_ (by simp)) (hjb u3_ (by simp))
private lemma aie {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
   z + z⁻¹ = w + w⁻¹ ↔ z = w ∨ z = w⁻¹ := by
 constructor
 · intro h
   have aP : (z - w) * (z * w - 1) = 0 := by
     have h1 := congr_arg (fun t => t * z * w) h
     simp only [add_mul, inv_mul_cancel₀ hz, mul_assoc] at h1
     have h2 : z * (z * w) + 1 * w = w * (z * w) + w⁻¹ * w * z := by
       linear_combination h1
     rw [inv_mul_cancel₀ hw] at h2; linear_combination h2
   rcases mul_eq_zero.mp aP with h1|h2
   · exact Or.inl (sub_eq_zero.mp h1)
   · right
     apply mul_right_cancel₀ hw
     rw [inv_mul_cancel₀ hw]; linear_combination h2
 · rintro (rfl|rfl)
   · rfl
   · rw [inv_inv, add_comm]
private lemma exists_mu60_rep {z : Fin 5 → ℂ}
   (mL : ∀ j, (z j) ^ 60 = 1) (hzne : ∀ j, z j ≠ 1 ∧ z j ≠ -1) :
   ∃ (r : Fin 5 → ℕ) (σ : Fin 5 → Bool), (∀ j, 1 ≤ r j ∧ r j ≤ 29) ∧
     (∀ j, z j = if σ j then root 60 (r j : ℤ) else (root 60 (r j : ℤ))⁻¹) ∧
     (∀ j, z j + (z j)⁻¹ = root 60 (r j : ℤ) + (root 60 (r j : ℤ))⁻¹) := by
 have hex : ∀ j : Fin 5, ∃ rj : ℕ, ∃ bj : Bool, (1 ≤ rj ∧ rj ≤ 29) ∧
     z j = if bj then root 60 (rj : ℤ) else (root 60 (rj : ℤ))⁻¹ := fun j => by
   obtain ⟨k, hkr, hk⟩ := f8 (by norm_num : 0 < 60) (mL j)
   have hklt : k < 60 := mem_range.mp hkr
   have hk0 : k ≠ 0 := fun h => (hzne j).1 (by rw [hk, h, Nat.cast_zero, r_0])
   have hk30 : k ≠ 30 := fun h => (hzne j).2 (by
     rw [hk, h]; simpa [r_0] using r_ah (by norm_num : 0 < 30) 0)
   by_cases hle : k ≤ 29
   · exact ⟨k, true, ⟨by omega, hle⟩, by simp [hk]⟩
   · refine ⟨60 - k, false, ⟨by omega, by omega⟩, ?_⟩
     simp only [false_eq_true, ↓reduceIte, hk, ← r_ng]
     exact (rt_e (by norm_num) _ _).mpr ⟨1, by omega⟩
 refine ⟨fun j => Classical.choose (hex j),
   fun j => Classical.choose (Classical.choose_spec (hex j)),
   fun j => (Classical.choose_spec (Classical.choose_spec (hex j))).1,
   fun j => (Classical.choose_spec (Classical.choose_spec (hex j))).2,
   fun j => ?_⟩
 rw [(Classical.choose_spec (Classical.choose_spec (hex j))).2]
 cases Classical.choose (Classical.choose_spec (hex j)) <;> simp [add_comm]

/-- **Theorem 1 (Universal Ten-Term Pentagonal Cyclotomic Classification).** For every positive
integer `N` and every five-tuple `z : Fin 5 →
ℂ` of `N`-th roots of unity with `z j ≠ ±1` satisfying the ten-term pentagonal relation
`∑_{j=0}^4 ζ₅^{2j} (z_j + z_j⁻¹) = 0`,
either: 1. `IsFivePlusFive z` (`z` splits into two vanishing `5`-cycles),
2. `IsFiveTwoCycles z` (`z` cancels in five opposite pairs),
3. `z` arises (up to `z_j ↔
z_j⁻¹`) from a cyclic shift of one of the `6` positive-inradius sporadic `((5 : 2) + 2 +
2)` tuples `sporadicAsymPos` in `μ₆₀` or its `30 - r` negative,
4. `z` arises from a cyclic shift of one of the `8` positive-inradius sporadic `(3 + 3 + 2 +
2)` tuples `sporadicThreePos` in `μ₆₀` or its `30 - r` negative,
or 5. `z` arises from a cyclic shift of one of the `4` zero-inradius sporadic `(3 + 3 + 2 +
2)` tuples `sporadicThreeZero` in `μ₆₀`. -/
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
  have htsum : ∑ x : TenIdx, pentTerm z x = 0 := by rw [hW]; exact hsum
  have gS : ∀ x ∈ (univ : Finset TenIdx), pentTerm z x ≠ 0 := by
    intro ⟨j, b⟩ _
    have hzj : z j ≠ 0 := fun h => by
      have := hzpow j; rw [h, zero_pow hN.ne'] at this; exact zero_ne_one this
    cases b <;> simp [pentTerm, r_n0, hzj]
  obtain ⟨R, τ, _, hpf, hsumR, hevenD, hτ⟩ := hU univ gS; rw [htsum] at hsumR
  rcases R.eq_empty_or_nonempty with hemp|hRne
  · right; left
    refine ⟨τ, fun x => (hτ x (by simp [hemp])).2.1, fun x => (hτ x (by simp [hemp])).2.2.1,
      fun x => (hτ x (by simp [hemp])).2.2.2⟩
  · by_cases h55 : IsFivePlusFive z
    · exact Or.inl h55
    · obtain ⟨r, σ, hr, hzσ, hzeq⟩ :=
        exists_mu60_rep (reduced_pow_sixty hN hzpow h55 hpf hsumR hτ hRne) hzne
      let φ : TenIdx → TenIdx := fun x => (x.1, if σ x.1 then x.2 else !x.2)
      have hφi : ∀ x, φ (φ x) = x := fun ⟨j, b⟩ => by dsimp only [φ]; cases σ j <;> cases b <;> rfl
      let eφ : TenIdx ≃ TenIdx := ⟨φ, φ, hφi, hφi⟩
      have hφt : ∀ x, pentTerm (fun j => root 60 (r j : ℤ)) (eφ x) = pentTerm z x := fun ⟨j,
        b⟩ => by
        dsimp only [eφ, Equiv.coe_fn_mk, φ, pentTerm]; rw [hzσ j]; cases σ j <;> cases b <;> simp
      have hsum' : ∑ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x = 0 := by
        rw [← Equiv.sum_comp eφ]; simpa only [hφt] using htsum
      rcases mu60_classify hr hsum' with ⟨w₁, w₂, e', h₁, h₂⟩ | ⟨τ', h1, h2, h3⟩ |
        ⟨k, g, hg, rfl|rfl⟩ | ⟨k, g, hg, rfl|rfl⟩ | ⟨k, g, hg, rfl⟩
      · exact Or.inl ⟨w₁, w₂, e'.trans eφ,
          fun k => by rw [Equiv.trans_apply, ← hφt]; simp only [eφ, Equiv.coe_fn_mk, hφi, h₁],
          fun k => by rw [Equiv.trans_apply, ← hφt]; simp only [eφ, Equiv.coe_fn_mk, hφi, h₂]⟩
      · refine Or.inr (Or.inl ⟨fun x => eφ (τ' (eφ x)), fun x h => h1 (eφ x) ?_,
          fun x => by change φ (τ' (φ (φ (τ' (φ x))))) = x; rw [hφi, h2, hφi],
          fun x => by rw [← hφt, ← hφt]; simp only [eφ, Equiv.coe_fn_mk, hφi]; exact h3 (φ x)⟩)
        have := congr_arg eφ h; simpa only [eφ, Equiv.coe_fn_mk, hφi] using this
      · exact Or.inr (Or.inr (Or.inl ⟨k, g, hg, Or.inl hzeq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨k, g, hg, Or.inr hzeq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, g, hg, Or.inl hzeq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, g, hg, Or.inr hzeq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, g, hg, hzeq⟩)))

/-- A constant-parity support-angle index tuple `d : Fin 5 → ℕ` in `{1, ..., 5n - 1}` of positive
inradius satisfying the ten-term pentagonal cyclotomic vanishing equation of order `10n`. -/
def IsSupportTuple (n : ℕ) (d : Fin 5 → ℕ) : Prop :=
  (∀ j : Fin 5, 1 ≤ d j ∧ d j ≤ 5 * n - 1 ∧ d j % 2 = d 0 % 2) ∧
  (∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
    (root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹) = 0) ∧
  0 < ∑ j : Fin 5, Real.cos (Real.pi * (d j : ℝ) / (5 * (n : ℝ)))

/-- Linear in-disk condition for all five vertices of a convex regular pentagon `{5}` with
support-angle indices `d` in a regular `5n`-gon. -/
def InPentagonDisk (n : ℕ) (d : Fin 5 → ℕ) : Prop :=
  ∀ j : Fin 5,
    2 * n ≤ d j + d (j + 1) ∧ d j ≤ d (j + 1) + 2 * n ∧
    d (j + 1) ≤ d j + 2 * n ∧ d j + d (j + 1) ≤ 8 * n
private def SDk (n : ℕ) (d : Fin 5 → ℕ) : Prop :=
 ∀ j : Fin 5,
   4 * n ≤ d j + d (j + 2) ∧ d j ≤ d (j + 2) + 4 * n ∧
   d (j + 2) ≤ d j + 4 * n ∧ d j + d (j + 2) ≤ 6 * n
private instance instDecidableInPentagonDisk (n : ℕ) : DecidablePred (InPentagonDisk n) :=
 fun d => by unfold InPentagonDisk; infer_instance
private instance instDecidableInPentagramDisk (n : ℕ) : DecidablePred (SDk n) :=
 fun d => by unfold SDk; infer_instance
private def fdE (m : ℕ) (e : ℤ) : ℕ :=
 let r := (e % (20 * (m : ℤ))).toNat
 if r ≤ 10 * m then r else 20 * m - r
private def dRw (m : ℕ) (s : ℤ) : Fin 5 → ℤ :=
 ![5 * (m : ℤ), -5 * (m : ℤ) + s, 3 * (m : ℤ) - s, -(m : ℤ) - s, 3 * (m : ℤ) + s]

/-- The one-parameter diameter-anchored support tuple `diamTuple m s : Fin 5 → ℕ` for `n = 2m`. -/
def diamTuple (m : ℕ) (s : ℤ) : Fin 5 → ℕ :=
  fun j =>
    let e : ℤ := ![5 * (m : ℤ), -5 * (m : ℤ) + s, 3 * (m : ℤ) - s, -(m : ℤ) - s, 3 * (m : ℤ) + s] j
    let r := (e % (20 * (m : ℤ))).toNat
    if r ≤ 10 * m then r else 20 * m - r
private lemma dm_e (m : ℕ) (s : ℤ) (j : Fin 5) :
   diamTuple m s j = fdE m (dRw m s j) := rfl
private lemma j9 {n : ℕ} (hn : 1 ≤ n) (e : ℤ) :
   root (10 * n) e + (root (10 * n) e)⁻¹ =
     ((2 * cos (rp * (e : ℝ) / (5 * (n : ℝ))) : ℝ) : ℂ) := by
 have hn' : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
 have hθ : 2 * rp * (e : ℝ) / ((10 * n : ℕ) : ℝ) =
     rp * (e : ℝ) / (5 * (n : ℝ)) := by push_cast; field_simp; ring1
 rw [← r_ng]; dsimp only [root]; have h1 : 2 * ↑rp * I * (e : ℂ) / ↑(10 * n) =
     ((2 * rp * (e : ℝ) / ((10 * n : ℕ) : ℝ) : ℝ) : ℂ) * I := by
   push_cast; ring1
 have h2 : 2 * ↑rp * I * ((-e : ℤ) : ℂ) / ↑(10 * n) =
     ((-(2 * rp * (e : ℝ) / ((10 * n : ℕ) : ℝ)) : ℝ) : ℂ) * I := by
   push_cast; ring1
 rw [h1, h2, hθ, Complex.exp_mul_I, Complex.exp_mul_I,
   Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
 push_cast; ring1
private lemma j8 (c : ℤ) (hc : ¬ (5 : ℤ) ∣ c) :
   ∑ k : Fin 5, root 5 (c * (k.val : ℤ)) = 0 := by
 have hne : root 5 c ≠ 1 := fun h => hc ((rt1 (by norm_num) c).mp h)
 have aP : (root 5 c - 1) * ∑ k : Fin 5, root 5 (c * (k.val : ℤ)) = 0 := by
   rw [sum_univ_five]
   have aF : ∀ t : ℕ, root 5 (c * (t : ℤ)) = (root 5 c) ^ t := fun t => (r_pw 5 c t).symm
   simp only [val_zero, val_one, val_two, show (3 : Fin 5).val = 3 from rfl,
     show (4 : Fin 5).val = 4 from rfl,
     Nat.cast_zero, cast_one, cast_ofNat]
   change (root 5 c - 1) * (root 5 (c * (0 : ℕ)) + root 5 (c * (1 : ℕ)) +
     root 5 (c * (2 : ℕ)) + root 5 (c * (3 : ℕ)) + root 5 (c * (4 : ℕ))) = 0
   rw [aF 0, aF 1, aF 2, aF 3, aF 4]
   calc (root 5 c - 1) * (root 5 c ^ 0 + root 5 c ^ 1 + root 5 c ^ 2 + root 5 c ^ 3 + root 5 c ^ 4)
       = (root 5 c) ^ 5 - 1 := by ring1
     _ = 0 := by rw [r_ps (by norm_num), sub_self]
 exact (mul_eq_zero.mp aP).resolve_left (sub_ne_zero.mpr hne)
private lemma g5 :
   let φ : ℝ := (1 + sqrt 5) / 2
   cos (rp / 5) = φ / 2 ∧
   cos (2 * rp / 5) = (φ - 1) / 2 ∧
   cos (4 * rp / 5) = -(φ / 2) ∧
   cos (rp / 3) = 1 / 2 := by
 have hsum : (∑ k : Fin 5, root 5 (k.val : ℤ)).re = 0 := by
   have := j8 1 (by omega); simpa [one_mul] using congr_arg Complex.re this
 have hre : ∀ k : ℕ, (root 5 (k : ℤ)).re = cos (2 * rp * (k : ℝ) / 5) := fun k => by
   dsimp only [root]; have : 2 * ↑rp * I * ((k : ℤ) : ℂ) / ↑(5 : ℕ) =
       ((2 * rp * (k : ℝ) / 5 : ℝ) : ℂ) * I := by push_cast; ring1
   rw [this]; exact Complex.exp_ofReal_mul_I_re _
 rw [sum_univ_five] at hsum; simp only [add_re, val_zero, val_one, val_two,
   show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl] at hsum
 rw [hre 0, hre 1, hre 2, hre 3, hre 4] at hsum
 simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, cast_one, cast_ofNat] at hsum
 set c₁ := cos (2 * rp / 5); set c₂ := cos (4 * rp / 5)
 have h1 : cos (2 * rp * 1 / 5) = c₁ := by congr 1; ring1
 have hc2 : cos (2 * rp * 2 / 5) = c₂ := by congr 1; ring1
 have hc3 : cos (2 * rp * 3 / 5) = c₂ := by
   rw [show 2 * rp * 3 / 5 = 2 * rp - 4 * rp / 5 by ring1,
     cos_two_pi_sub]
 have hc4 : cos (2 * rp * 4 / 5) = c₁ := by
   rw [show 2 * rp * 4 / 5 = 2 * rp - 2 * rp / 5 by ring1,
     cos_two_pi_sub]
 rw [h1, hc2, hc3, hc4] at hsum; have hdbl : c₂ = 2 * c₁ ^ 2 - 1 := by
   dsimp [c₁, c₂]; rw [show 4 * rp / 5 = 2 * (2 * rp / 5) by ring1, Real.cos_two_mul]
 have hc₁_pos : 0 < c₁ := cos_pos_of_mem_Ioo
   ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
 have hcs : c₁ + c₂ = -1 / 2 := by linarith
 have hquad : (4 * c₁ + 1) ^ 2 = 5 := by linear_combination 8 * hcs - 8 * hdbl
 have hsq5 : (sqrt 5) ^ 2 = 5 := sq_sqrt (by norm_num)
 have hs5_pos : 0 < sqrt 5 := sqrt_pos.mpr (by norm_num)
 have hc₁_val : 4 * c₁ + 1 = sqrt 5 := ((Real.sqrt_eq_iff_eq_sq (by norm_num)
   (by linarith)).mpr hquad.symm).symm
 have hpi5 : cos (rp / 5) = -c₂ := by
   dsimp [c₂]; rw [show 4 * rp / 5 = rp - rp / 5 by ring1, cos_pi_sub, neg_neg]
 exact ⟨by linarith, by linarith, by linarith, Real.cos_pi_div_three⟩
private lemma fin5_double_ortho (f : Fin 5 → Fin 5)
   (hp : Injective (fun j => 2 * j + f j))
   (hm : Injective (fun j => 2 * j - f j)) :
   (∀ j, f j = f 0) ∨ Injective f := by
 by_cases bD : Injective f
 · exact Or.inr bD
 · left
   have gO : ∃ a b : Fin 5, a ≠ b ∧ f a = f b := by
     by_contra aG
     exact bD fun a b hab => by by_contra hne; exact aG ⟨a, b, hne, hab⟩
   obtain ⟨a, b, hab, hfab⟩ := gO; set c := f a; set g : Fin 5 → Fin 5 := fun j => f j - c
   have hga : g a = 0 := sub_self c; have hgb : g b = 0 := by dsimp [g, c]; rw [← hfab, sub_self]
   have hg0 : ∀ x : Fin 5, x ≠ a → x ≠ b → 2 * x ≠ a + b → g x = 0 := by
     intro x hxa hxb hxab
     have hfg : f x = g x + c := (sub_add_cancel (f x) c).symm
     have h2s : ∀ u v : Fin 5, 2 * (u - v) = u + u - v - v := fun u v => by
       fin_cases u <;> fin_cases v <;> rfl
     have h2m : ∀ u : Fin 5, 2 * u = u + u := fun u => by fin_cases u <;> rfl
     have n1 : g x ≠ 2 * (a - x) := fun h => hxa (hp (by
       dsimp only [c] at hfg ⊢; rw [hfg, h, h2s, h2m, h2m]; abel))
     have n2 : g x ≠ 2 * (b - x) := fun h => hxb (hp (by
       dsimp only [c] at hfg hfab ⊢; rw [hfg, h, hfab, h2s, h2m, h2m]; abel))
     have n3 : g x ≠ 2 * (x - a) := fun h => hxa (hm (by
       dsimp only [c] at hfg ⊢; rw [hfg, h, h2s, h2m, h2m]; abel))
     have n4 : g x ≠ 2 * (x - b) := fun h => hxb (hm (by
       dsimp only [c] at hfg hfab ⊢; rw [hfg, h, hfab, h2s, h2m, h2m]; abel))
     have := val_ne_of_ne hab; have := val_ne_of_ne hxa; have := val_ne_of_ne hxb
     have hxab' : (2 * x.val) % 5 ≠ (a.val + b.val) % 5 := fun h => hxab (Fin.ext (by
         simpa [val_mul, val_add] using h))
     have v1 : (g x).val ≠ (2 * (a.val + 5 - x.val)) % 5 := fun h => n1 (Fin.ext (by
         have := a.isLt; have := x.isLt; rw [h, val_mul, val_sub]; omega))
     have v2 : (g x).val ≠ (2 * (b.val + 5 - x.val)) % 5 := fun h => n2 (Fin.ext (by
         have := b.isLt; have := x.isLt; rw [h, val_mul, val_sub]; omega))
     have v3 : (g x).val ≠ (2 * (x.val + 5 - a.val)) % 5 := fun h => n3 (Fin.ext (by
         have := a.isLt; have := x.isLt; rw [h, val_mul, val_sub]; omega))
     have v4 : (g x).val ≠ (2 * (x.val + 5 - b.val)) % 5 := fun h => n4 (Fin.ext (by
         have := b.isLt; have := x.isLt; rw [h, val_mul, val_sub]; omega))
     have hna : x.val ≠ a.val := fun h => hxa (Fin.ext h)
     have hnb : x.val ≠ b.val := fun h => hxb (Fin.ext h)
     have hnab : (2 * x.val) % 5 ≠ (a.val + b.val) % 5 := fun h =>
       hxab (Fin.ext (by simp [val_mul, val_add, h]))
     have nJ : a.val ≠ b.val := fun h => hab (Fin.ext h)
     clear hga hgb hfg n1 n2 n3 n4 h2s h2m
     have nF : ∀ a' b' x' gv : ℕ, a' < 5 → b' < 5 → x' < 5 → gv < 5 →
         x' ≠ a' → x' ≠ b' → a' ≠ b' → (2 * x') % 5 ≠ (a' + b') % 5 →
         gv ≠ (2 * (a' + 5 - x')) % 5 → gv ≠ (2 * (b' + 5 - x')) % 5 →
         gv ≠ (2 * (x' + 5 - a')) % 5 → gv ≠ (2 * (x' + 5 - b')) % 5 → gv = 0 := by
       intro a' b' x' gv ha' hb' hx' hgv n1 n2 n3 n4 m1 m2 m3 m4
       rcases (by omega : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 ∨ a' = 4) with rfl|rfl|rfl|rfl|rfl <;>
         rcases (by omega : b' = 0 ∨ b' = 1 ∨ b' = 2 ∨ b' = 3 ∨ b' =
                     4) with rfl|rfl|rfl|rfl|rfl <;>
         rcases (by omega : x' = 0 ∨ x' = 1 ∨ x' = 2 ∨ x' = 3 ∨ x' =
                     4) with rfl|rfl|rfl|rfl|rfl <;>
           first | exact (n1 rfl).elim | exact (n2 rfl).elim | exact (n3 rfl).elim | omega
     exact Fin.ext (nF a.val b.val x.val (g x).val a.isLt b.isLt x.isLt (g x).isLt
       hna hnb nJ hnab v1 v2 v3 v4)
   have gE : ∑ j : Fin 5, g j = 0 := by
     have bM : Bijective (fun j => 2 * j + f j) := Finite.injective_iff_bijective.mp hp
     have hs1 : ∑ j : Fin 5, (2 * j + f j) = ∑ j : Fin 5, j :=
       sum_bijective _ bM _ _ (fun _ => rfl)
     have hs2 : ∑ j : Fin 5, j = (0 : Fin 5) := by
       rw [sum_univ_five]; rfl
     have hsc : ∑ _j : Fin 5, c = (0 : Fin 5) := by
       rw [sum_univ_five]; exact Fin.ext (by simp [val_add]; omega)
     rw [sum_add_distrib, ← mul_sum, hs2, mul_zero, zero_add] at hs1
     dsimp [g]; rw [sum_sub_distrib, hs1, hsc, sub_self]
   let m : Fin 5 := 3 * (a + b)
   have hgm : ∀ x : Fin 5, x ≠ m → g x = 0 := by
     intro x hxm
     by_cases hxa : x = a; · exact hxa ▸ hga
     · by_cases hxb : x = b; · exact hxb ▸ hgb
       · refine hg0 x hxa hxb fun h2 => hxm (Fin.ext ?_)
         have : (2 * x.val) % 5 = (a.val + b.val) % 5 := by
           simpa [val_mul, val_add] using congr_arg Fin.val h2
         dsimp [m]; rw [val_mul, val_add]; have := a.isLt; have := b.isLt; have := x.isLt; omega
   have hgm0 : g m = 0 := by
     rw [← add_sum_erase _ _ (mem_univ m),
       sum_eq_zero (fun x hx => hgm x (ne_of_mem_erase hx)), add_zero] at gE
     exact gE
   have aG : ∀ x : Fin 5, f x = c := fun x =>
     sub_eq_zero.mp (if hx : x = m then hx ▸ hgm0 else hgm x hx)
   intro j; rw [aG j, aG 0]
private lemma f5pc {u : Fin 5 → ℕ} {a b sh : ℕ}
   (ha : a = 2 ∧ b = 4 ∧ sh = 5 ∨ a = 1 ∧ b = 3 ∧ sh = 4) (hu : ∀ j, u j = a ∨ u j = b)
   (hs : ∀ t < 5, (∑ j : Fin 5, ((if (2 * j.val + u j / 2) % 5 = t then 1 else 0) +
     (if (2 * j.val + (sh - u j / 2)) % 5 = t then 1 else 0))) = 2) :
   ∀ j, u j = u 0 := by
 let v : Fin 5 → ℕ := fun j => if u j = a then 1 else 0
 have hab : a ≠ b := by rcases ha with ⟨rfl, rfl, _⟩|⟨rfl, rfl, _⟩ <;> omega
 have hf : ∀ (t c₁ c₂ c : ℕ) (j : Fin 5),
   c₁ % 5 ≠ c₂ % 5 → (u j = a → c = c₁) → (u j = b → c = c₂) →
     (if (2 * j.val + c) % 5 = t then 1 else 0) =
     if (2 * j.val + c₁) % 5 = t then v j else if (2 * j.val + c₂) % 5 = t then 1 - v j else 0 :=
   fun t c₁ c₂ c j hd ga gb => by
     rcases hu j with h|h
     · simp [v, h, ga h]
     · rw [gb h]; by_cases e : (2 * j.val + c₁) % 5 = t
       · simp [v, h, hab.symm, e, show (2 * j.val + c₂) % 5 ≠ t by omega]
       · simp [v, h, hab.symm, e]
 have d1 : (a / 2) % 5 ≠ (b / 2) % 5 := by rcases ha with ⟨rfl, rfl, _⟩|⟨rfl, rfl, _⟩ <;> omega
 have d2 : (sh - a / 2) % 5 ≠ (sh - b / 2) % 5 := by rcases ha with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl,
   rfl⟩ <;> omega
 have hs' : ∀ t < 5, (∑ j : Fin 5,
     ((if (2 * j.val + a / 2) % 5 = t then v j else if (2 * j.val + b / 2) % 5 = t then 1 -
       v j else 0) +
      (if (2 * j.val + (sh - a / 2)) % 5 = t then v j else if (2 * j.val + (sh - b / 2)) % 5 =
        t then 1 - v j else 0))) = 2 :=
   fun t ht => (sum_congr rfl fun j _ => congr_arg₂ _
     (hf t _ _ _ j d1 (fun h => by rw [h]) (fun h => by rw [h])).symm
     (hf t _ _ _ j d2 (fun h => by rw [h]) (fun h => by rw [h])).symm).trans (hs t ht)
 clear hs hf d1 d2; have vb : ∀ j, v j ≤ 1 := fun j => by dsimp [v]; split_ifs <;> omega
 have hve : v 1 = v 0 ∧ v 2 = v 0 ∧ v 3 = v 0 ∧ v 4 = v 0 := by
   have := vb 0; have := vb 1; have := vb 2; have := vb 3; have := vb 4
   rcases ha with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩
   all_goals
     have q0 := hs' 0 (by omega); have q1 := hs' 1 (by omega); have q2 := hs' 2 (by omega)
     have q3 := hs' 3 (by omega); have q4 := hs' 4 (by omega); clear hs'
     simp only [sum_univ_five, isValue, val_zero, val_one, val_two,
       show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
       Nat.reduceDiv, Nat.reduceSub, reduceMul, Nat.reduceAdd, reduceMod,
       reduceEqDiff, ↓reduceIte, add_zero, zero_add] at q0 q1 q2 q3 q4
     omega
 intro j; have : v j = v 0 := by fin_cases j <;> simp [hve]
 rcases hu j with ej|ej <;> rcases hu 0 with e0|e0 <;> simp_all [v]
private lemma fpfq {n : ℕ} (hn : 1 ≤ n) (k u t : ℕ) (_ : k < 5) (hu : u < 5) (hu0 : u ≠ 0) :
   (((4 * n * k + u * n) % (10 * n) = 2 * n * t) ↔ (2 * k + u / 2) % 5 = t ∧ u % 2 = 0) ∧
   (((4 * n * k + 10 * n - u * n) % (10 * n) = 2 * n * t) ↔ (2 * k + (5 - u / 2)) % 5 = t ∧ u % 2 =
     0) ∧
   (((4 * n * k + u * n) % (10 * n) = n + 2 * n * t) ↔ (2 * k + u / 2) % 5 = t ∧ u % 2 = 1) ∧
   (((4 * n * k + 10 * n - u * n) % (10 * n) = n + 2 * n * t) ↔ (2 * k + (4 - u / 2)) % 5 = t ∧
     u % 2 = 1) := by
 have hf : ∀ c r : ℕ,
   r < 2 → (n * (2 * c + r)) % (10 * n) = n * (2 * (c % 5) + r) := fun c r hr => by
   have eM : n * (2 * c + r) = 10 * n * (c / 5) + n * (2 * (c % 5) + r) := by
     conv_lhs => rw [← mod_add_div c 5]
     ring1
   rw [eM,
     Nat.mul_add_mod_self_left,
       mod_eq_of_lt (by simpa [mul_comm n 10] using Nat.mul_lt_mul_of_pos_left (show 2 * (c % 5) +
                         r < 10 by omega) hn)]
 have h1 : (4 * n * k + u * n) % (10 * n) = n * (2 * ((2 * k + u / 2) % 5) + u % 2) := by
   have he : 4 * n * k + u * n = n * (2 * (2 * k + u / 2) + u % 2) := by
     conv_lhs => rw [← mod_add_div u 2]
     ring1
   rw [he]; exact hf _ _ (by omega)
 have h2 : (4 * n * k + 10 * n - u * n) % (10 * n) = n * (2 * ((2 * k + (5 - (u + 1) / 2)) % 5) +
   u % 2) := by
   have hle : u * n ≤ 4 * n * k + 10 * n := le_add_of_le_right (Nat.mul_le_mul_right n (by omega))
   rw [show 4 * n * k + 10 * n - u * n = n * (2 * (2 * k + (5 - (u + 1) / 2)) + u % 2) by
     have h10 : 2 * (5 - (u + 1) / 2) + u % 2 + u = 10 := by omega
     have h10z : (10 : ℤ) = 2 * ↑(5 - (u + 1) / 2) + (u : ℤ) % 2 + ↑u :=
       Int.natCast_emod u 2 ▸ (by exact_mod_cast h10.symm : (10 : ℤ) = 2 * ↑(5 - (u + 1) / 2) +
                                   ↑(u % 2) + ↑u)
     zify [hle]; linear_combination (n : ℤ) * h10z]
   exact hf _ _ (by omega)
 have hm : ∀ a b, n * a = n * b ↔ a = b := fun a b => Nat.mul_right_inj (by omega)
 rw [h1, h2, show n + 2 * n * t = n * (2 * t + 1) by ring1, show 2 * n * t = n * (2 * t) by ring1,
   hm, hm, hm, hm]
 rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl|rfl|rfl|rfl <;> omega
private lemma fivePlusFive_concentric {n : ℕ} (hn : 1 ≤ n) {d : Fin 5 → ℕ}
   (hd : ∀ j, 1 ≤ d j ∧ d j ≤ 5 * n - 1)
   (aE : 0 < ∑ j : Fin 5, cos (rp * (d j : ℝ) / (5 * (n : ℝ))))
   (h55 : IsFivePlusFive (fun j => root (10 * n) (d j : ℤ))) :
   ∃ d₀ ∈ Icc 1 ((5 * n - 1) / 2), d = fun _ => d₀ := by
 set z : Fin 5 → ℂ := fun j => root (10 * n) (d j : ℤ)
 have hN : 0 < 10 * n := by omega
 obtain ⟨w₁, w₂, e, he₁, he₂⟩ := h55
 have gL : ∀ k : ℤ, root 5 k = root (10 * n) (2 * (n : ℤ) * k) := fun k => by
   rw [show 10 * n = (2 * n) * 5 by ring1, show 2 * (n : ℤ) * k = ↑(2 * n) * k by push_cast; ring1]
   exact (rml (by omega : 2 * n ≠ 0) 5 k).symm
 let en : TenIdx → ℕ := fun x =>
   if x.2 then (4 * n * x.1.val + d x.1) % (10 * n) else (4 * n * x.1.val + 10 * n - d x.1) % (10 *
     n)
 have hen : ∀ x, pentTerm z x = root (10 * n) (en x : ℤ) := fun ⟨j, s⟩ => by
   have hp : pentTerm z (j,
     s) = root (10 * n) (4 * (n : ℤ) * j.val + if s then (d j : ℤ) else -d j) := by
     have h5 : root 5 (2 * (j.val : ℤ)) = root (10 * n) (4 * (n : ℤ) * j.val) :=
       by rw [gL]; congr 1; ring1
     cases s <;> simp [pentTerm, z, h5, ← r_ng, ← r_ad]
   rw [hp, rt_e hN]; have := (hd j).2; cases s <;> dsimp only [en, ↓reduceIte, false_eq_true]
   · set U := 4 * n * j.val + 10 * n - d j
     have hm : ((U % (10 * n) : ℕ) : ℤ) + (10 * n : ℕ) * (U / (10 * n) : ℕ) = U :=
       by exact_mod_cast mod_add_div U (10 * n)
     exact ⟨(U / (10 * n) : ℤ) - 1, by
       have hu : (U : ℤ) = 4 * n * j.val + 10 * n - d j := by
         dsimp only [U]; rw [Nat.cast_sub (by omega : d j ≤ _)]; push_cast; ring1
       push_cast at hm ⊢; linarith⟩
   · set U := 4 * n * j.val + d j
     have hm : ((U % (10 * n) : ℕ) : ℤ) + (10 * n : ℕ) * (U / (10 * n) : ℕ) = U :=
       by exact_mod_cast mod_add_div U (10 * n)
     exact ⟨(U / (10 * n) : ℤ), by
       have hu : (U : ℤ) = 4 * n * j.val + d j := by dsimp only [U]; push_cast; ring1
       simp only [↓reduceIte]; push_cast at hm ⊢; linarith⟩
 have fD : ∀ w : ℂ, (∃ x, w = pentTerm z x) → ∃ a < 2 * n, ∃ q : Fin 5,
     ∀ k : Fin 5, w * root 5 ((k - q).val : ℤ) = root (10 * n) ((a : ℤ) + 2 * n * k.val) := by
   rintro w ⟨x, rfl⟩
   obtain ⟨a₀, ha₀, heq⟩ := f8 (z := pentTerm z x) hN (by rw [hen, r_ps hN.ne'])
   have hlt := mem_range.mp ha₀
   refine ⟨a₀ % (2 * n), mod_lt _ (by omega), ⟨a₀ / (2 * n), div_lt_of_lt_mul (by linarith)⟩,
     fun k => ?_⟩
   rw [heq, gL, ← r_ad, rt_e hN, val_sub]
   have hd0 : (a₀ : ℤ) = (a₀ % (2 * n) : ℕ) + 2 * n * (a₀ / (2 * n) : ℕ) :=
     by exact_mod_cast (mod_add_div a₀ (2 * n)).symm
   obtain ⟨t, ht⟩ : (5 : ℤ) ∣ (((k.val + (5 - a₀ / (2 * n))) % 5 : ℕ) : ℤ) - ((k.val : ℤ) -
     (a₀ / (2 * n) : ℕ)) :=
     by have := k.isLt; have : a₀ / (2 * n) < 5 := div_lt_of_lt_mul (by linarith); omega
   exact ⟨t, by rw [Nat.add_comm k.val] at ht; push_cast at hd0 ht ⊢; linear_combination 2 *
                 (n : ℤ) * ht + hd0⟩
 obtain ⟨a, ha_lt, qa, hqa⟩ := fD w₁ ⟨e (true, 0), by simpa [r_0] using (he₁ 0).symm⟩
 obtain ⟨b, hb_lt, qb, hqb⟩ := fD w₂ ⟨e (false, 0), by simpa [r_0] using (he₂ 0).symm⟩
 let e' : Bool × Fin 5 ≃ TenIdx :=
   { toFun := fun p => e (p.1, p.2 - if p.1 then qa else qb)
     invFun := fun x => ((e.symm x).1, (e.symm x).2 + if (e.symm x).1 then qa else qb)
     left_inv := fun ⟨_, _⟩ => by simp
     right_inv := fun _ => by simp }
 have he' : ∀ (s : Bool) (k : Fin 5), pentTerm z (e' (s, k)) =
     root (10 * n) (((if s then a else b : ℕ) : ℤ) + 2 * n * k.val) := fun s k => by
   cases s <;> [exact (he₂ _).trans (hqb k); exact (he₁ _).trans (hqa k)]
 have dD : ∀ (s : Bool) (k : Fin 5), en (e' (s, k)) = (if s then a else b) + 2 * n * k.val :=
   fun s k => by
     rcases (rt_e hN _ _).mp ((hen _).symm.trans (he' s k)) with ⟨q, hq⟩
     have : en (e' (s, k)) < 10 * n := by dsimp [en]; split_ifs <;> exact mod_lt _ hN
     have : (if s then a else b) < 2 * n := by cases s <;> assumption
     have := k.isLt; have h1z : (en (e' (s, k)) : ℤ) < 10 * n := by exact_mod_cast ‹en _ < _›
     have h2z : ((if s then a else b : ℕ) : ℤ) < 2 * n :=
       by exact_mod_cast ‹(if s then a else b) < _›
     have h3z : (k.val : ℤ) ≤ 4 := by omega
     have : q = 0 := by
       have hm1 : (0 : ℤ) ≤ 2 * n * k.val := by positivity
       have hm2 : 2 * (n : ℤ) * k.val ≤ 2 * n * 4 := mul_le_mul_of_nonneg_left h3z (by positivity)
       have g1 : (0 : ℤ) ≤ (en (e' (s, k)) : ℤ) := Nat.cast_nonneg _
       have g2 : (0 : ℤ) ≤ ((if s then a else b : ℕ) : ℤ) := Nat.cast_nonneg _
       have hdif : (en (e' (s,
         k)) : ℤ) - (((if s then a else b : ℕ) : ℤ) + 2 * n * k.val) = (10 * (n : ℤ)) * q := by
         push_cast at hq ⊢; linarith
       have h0 := Int.eq_zero_of_abs_lt_dvd ⟨q, hdif⟩ (abs_lt.mpr ⟨by linarith, by linarith⟩)
       exact mul_left_cancel₀ (by positivity : (10 * (n : ℤ)) ≠ 0) (by linarith)
     subst this
     exact_mod_cast (show (en (e' (s,
       k)) : ℤ) = ↑((if s then a else b) + 2 * n * k.val) by push_cast at hq ⊢; linarith)
 have hab_mod : a + b = 0 ∨ a + b = 2 * n := by
   have hp1 : ∏ x : TenIdx, pentTerm z x = 1 := by
     rw [Fintype.prod_prod_type]
     have hpr : ∀ j : Fin 5, pentTerm z (j, true) * pentTerm z (j, false) = root 5 (4 * j.val) :=
       fun j => j6 (fun _ => r_n0 _ _) (j, true)
     simp only [prod_bool, hpr, Fin.prod_univ_five, ← r_ad]
     exact (rt1 (by norm_num) _).mpr ⟨8, by norm_num⟩
   rw [← Equiv.prod_comp e', Fintype.prod_prod_type] at hp1
   simp only [prod_bool, he', ↓reduceIte, false_eq_true, Fin.prod_univ_five, ← r_ad] at hp1
   rcases (rt1 hN _).mp hp1 with ⟨q, hq⟩
   simp only [val_zero, val_one, val_two, show (3 : Fin 5).val = 3 from rfl,
     show (4 : Fin 5).val = 4 from rfl] at hq
   have : 5 * ((a : ℤ) + b) = 10 * n * (q - 4) := by push_cast at hq; linarith
   have : q = 4 ∨ q = 5 := by have : 0 ≤ q - 4 ∧ q - 4 < 2 :=
     ⟨nonneg_of_mul_nonneg_right (show 0 ≤ 10 * (n : ℤ) * (q - 4) by linarith) (by positivity),
     lt_of_mul_lt_mul_left (show 10 * (n : ℤ) * (q - 4) < 10 * n *
     2 by linarith) (by positivity)⟩; omega
   rcases this with rfl|rfl <;> omega
 suffices hconst : ∀ j : Fin 5, d j = d 0 by
   refine ⟨d 0, mem_Icc.mpr ⟨(hd 0).1, ?_⟩, funext hconst⟩
   simp only [hconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at aE
   by_contra hgt
   have : cos (rp * (d 0 : ℝ) / (5 * n)) ≤ cos (rp / 2) :=
     strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
       ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
         have hd05 : d 0 ≤ 5 * n := by have := (hd 0).2; omega
         exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd05) pi_pos.le)⟩
       ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by
         linarith [mul_le_mul_of_nonneg_left (show 5 * (n : ℝ) ≤ 2 *
           d 0 by exact_mod_cast (show 5 * n ≤ 2 * d 0 by omega)) pi_pos.le]))
   rw [cos_pi_div_two] at this; linarith
 have jC : ∀ j, en (j, true) % (2 * n) = d j % (2 * n) := fun j => by
   dsimp [en]; rw [Nat.mod_mod_of_dvd _ ⟨5, by ring1⟩,
     show 4 * n * j.val + d j = d j + 2 * n * (2 * j.val) by ring1, add_mul_mod_self_left]
 by_cases hab : a = b
 · have gD : ∀ t < 5, (∑ j : Fin 5, ((if en (j, true) = a + 2 * n * t then 1 else 0) +
       (if en (j, false) = a + 2 * n * t then 1 else 0))) = 2 := fun t ht => by
     have hset : univ.filter (fun x : TenIdx => en x = a + 2 * n * t) =
         {e' (true, ⟨t, ht⟩), e' (false, ⟨t, ht⟩)} := by
       ext x; obtain ⟨⟨s, k⟩, rfl⟩ := e'.surjective x
       simp only [mem_filter, mem_univ, true_and, mem_insert,
         mem_singleton, e'.injective.eq_iff, dD, ← hab, Prod.mk.injEq, ext_iff]
       cases s <;> simp [Nat.ne_of_gt hn]
     have hc := congr_arg Finset.card hset
     rw [card_pair (fun h => by cases e'.injective h), card_filter,
       sum_prod_type] at hc
     simpa only [sum_bool] using hc
   have hmd : ∀ j, d j % (2 * n) = a := fun j => by
     rw [← jC j]; obtain ⟨⟨s, k⟩, hsk⟩ := e'.surjective (j, true)
     rw [← hsk, dD, ← hab]; cases s <;> simp [add_mul_mod_self_left, mod_eq_of_lt ha_lt]
   have hda : ∀ j, (a = 0 → ∃ u, (u = 2 ∨ u = 4) ∧ d j = u * n) ∧
       (a = n → ∃ u, (u = 1 ∨ u = 3) ∧ d j = u * n) := fun j => by
     have := hd j; have h1 := hmd j; have h2 := mod_add_div (d j) (2 * n)
     have hq : d j / (2 * n) < 3 := div_lt_of_lt_mul (by omega)
     set q := d j / (2 * n); clear_value q; have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
     refine ⟨fun h0 => ?_, fun h1' => ?_⟩ <;> (rw [h1] at h2; rcases hq3 with rfl|rfl|rfl <;>
       first | (exfalso; omega) | exact ⟨_, Or.inl rfl, by linarith⟩
             | exact ⟨_, Or.inr rfl, by linarith⟩)
   rcases (by omega : a = 0 ∨ a = n) with ha0|han
   · choose u hu hdu using fun j => (hda j).1 ha0
     intro j; rw [hdu j, hdu 0]; congr 1
     refine f5pc (Or.inl ⟨rfl, rfl, rfl⟩) hu (fun t ht => ?_) j
     refine (sum_congr rfl fun i _ => ?_).trans (gD t ht)
     have hi : u i < 5 ∧ u i ≠ 0 ∧ u i % 2 = 0 := by rcases hu i with h|h <;> omega
     have qs := fpfq hn i.val (u i) t i.isLt hi.1 hi.2.1
     simp only [en, ↓reduceIte, false_eq_true, ha0, zero_add, hdu i, qs.1, qs.2.1, hi.2.2,
       and_true]
   · choose u hu hdu using fun j => (hda j).2 han
     intro j; rw [hdu j, hdu 0]; congr 1
     refine f5pc (Or.inr ⟨rfl, rfl, rfl⟩) hu (fun t ht => ?_) j
     refine (sum_congr rfl fun i _ => ?_).trans (gD t ht)
     have hi : u i < 5 ∧ u i ≠ 0 ∧ u i % 2 = 1 := by rcases hu i with h|h <;> omega
     have qs := fpfq hn i.val (u i) t i.isLt hi.1 hi.2.1
     simp only [en, ↓reduceIte, false_eq_true, han, hdu i, qs.2.2.1, qs.2.2.2, hi.2.2, and_true]
 · have mG : b = 2 * n - a := by omega
   have nR : ∀ j, en (j, false) % (2 * n) = (10 * n - d j) % (2 * n) := fun j => by
     have := (hd j).2; dsimp [en]; rw [Nat.mod_mod_of_dvd _ ⟨5, by ring1⟩,
       show 4 * n * j.val + 10 * n - d j = (10 * n - d j) + 2 * n * (2 *
         j.val) by zify [show d j ≤ 10 * n by omega,
                                               show d j ≤ 4 * n * j.val + 10 * n by omega]; ring1,
       add_mul_mod_self_left]
   have eV : ∀ x, (e'.symm x).1 = true ↔ en x % (2 * n) = a := fun x => by
     obtain ⟨⟨s, k⟩, rfl⟩ := e'.surjective x
     cases s <;> simp [dD, add_mul_mod_self_left, mod_eq_of_lt ha_lt,
       mod_eq_of_lt hb_lt, Ne.symm hab]
   have fR : ∀ j, (en (j, true) % (2 * n) + en (j, false) % (2 * n)) % (2 * n) = 0 := fun j => by
     rw [jC, nR, ← Nat.add_mod, show d j + (10 * n - d j) = 2 * n * 5 by
       have := (hd j).2; omega, Nat.mul_mod_right]
   have hσ_ex : ∀ j, ∃ s : Bool, (e'.symm (j, s)).1 = true ∧ (e'.symm (j,
     !s)).1 = false := fun j => by
     have dN : ∀ s, en (j, s) % (2 * n) = a ∨ en (j, s) % (2 * n) = b := fun s => by
       obtain ⟨⟨t, k⟩, htk⟩ := e'.surjective (j, s); rw [← htk, dD]
       cases t <;> simp [add_mul_mod_self_left, mod_eq_of_lt ha_lt, mod_eq_of_lt hb_lt]
     have d9 : en (j, true) % (2 * n) ≠ en (j, false) % (2 * n) := fun he => by
       have hp := fR j; rw [← he] at hp
       have h0n : ∀ x < 2 * n, (x + x) % (2 * n) = 0 → x = 0 ∨ x = n := fun x hx h0 => by
         have hm := mod_add_div (x + x) (2 * n)
         have hq : (x + x) / (2 * n) < 2 := div_lt_of_lt_mul (by omega)
         set qx := (x + x) / (2 * n); clear_value qx; rw [h0] at hm; rcases
           (by omega : qx = 0 ∨ qx = 1) with rfl|rfl
         · exact Or.inl (by simp at hm; omega)
         · exact Or.inr (by simp at hm; omega)
       rcases dN true with h|h
       · have := h0n a ha_lt (h ▸ hp); omega
       · have := h0n b hb_lt (h ▸ hp); omega
     rcases dN true with ht|ht
     · have hf := (dN false).resolve_left (fun h => d9 (ht.trans h.symm))
       exact ⟨true, (eV _).mpr ht,
         Bool.eq_false_iff.mpr fun h => hab (((eV _).mp h).symm.trans hf)⟩
     · have hf := (dN false).resolve_right (fun h => d9 (ht.trans h.symm))
       exact ⟨false, (eV _).mpr hf,
         Bool.eq_false_iff.mpr fun h => hab (((eV _).mp h).symm.trans ht)⟩
   choose σ hσt hσf using hσ_ex
   let k₁ : Fin 5 → Fin 5 := fun j => (e'.symm (j, σ j)).2
   let k₂ : Fin 5 → Fin 5 := fun j => (e'.symm (j, !(σ j))).2
   have hk1 : ∀ j, e' (true, k₁ j) = (j, σ j) := fun j => by
     rw [show (true, k₁ j) = e'.symm (j, σ j) from Prod.ext (hσt j).symm rfl,
       Equiv.apply_symm_apply]
   have hk₂ : ∀ j, e' (false, k₂ j) = (j, !(σ j)) := fun j => by
     rw [show (false, k₂ j) = e'.symm (j, !(σ j)) from Prod.ext (hσf j).symm rfl,
       Equiv.apply_symm_apply]
   have nP : ∀ j : Fin 5, k₁ j + k₂ j + 1 = 4 * j := fun j => by
     have htf : (en (j, σ j) + en (j, !(σ j))) % (10 * n) = (8 * n * j.val) % (10 * n) := by
       have h0 : (en (j, true) + en (j, false)) % (10 * n) = (8 * n * j.val) % (10 * n) := by
         dsimp [en]
         rw [← Nat.add_mod,
           show 4 * n * j.val + d j + (4 * n * j.val + 10 * n - d j) = 8 * n * j.val + 10 * n by
           zify [show d j ≤ 4 * n * j.val + 10 * n by have := (hd j).2; omega]; ring1,
             add_mod_right]
       cases σ j <;> simpa [add_comm] using h0
     rw [← hk1 j, ← hk₂ j, dD, dD] at htf; simp only [↓reduceIte, false_eq_true] at htf
     rw [show a + 2 * n * (k₁ j).val + (b + 2 * n * (k₂ j).val) = 2 * n * ((k₁ j).val +
       (k₂ j).val + 1)
         by linarith [show a + b = 2 * n from by omega], show 10 * n = 2 * n * 5 by ring1,
           show 8 * n * j.val = 2 * n * (4 * j.val) by ring1,
         Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at htf
     have := eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) htf
     exact Fin.ext (by simp [val_add, val_mul]; omega)
   let f : Fin 5 → Fin 5 := fun j => k₁ j - 2 * j
   have hfp : Injective (fun j => 2 * j + f j) := fun i j h =>
     congr_arg Prod.fst ((hk1 i).symm.trans ((congr_arg (fun k => e' (true, k))
       (by simpa [f] using h)).trans (hk1 j)))
   have hfm : Injective (fun j => 2 * j - f j) := fun i j h => by
     have h4 : ∀ u : Fin 5, 2 * u - f u = k₂ u + 1 := fun u => by
       have := nP u; dsimp [f]; rw [show 2 * u - (k₁ u - 2 * u) = 4 * u - k₁ u by
         rw [show (4 : Fin 5) * u = 2 * u + 2 * u by fin_cases u <;> rfl]; abel, ← this]; abel
     dsimp only at h; rw [h4, h4] at h
     exact congr_arg Prod.fst ((hk₂ i).symm.trans ((congr_arg (fun k => e' (false, k))
       (add_right_cancel h)).trans (hk₂ j)))
   have hz_f : ∀ j,
     (if σ j then z j else (z j)⁻¹) = root (10 * n) a * root 5 (f j).val := fun j => by
     have h1 := he' true (k₁ j); rw [hk1 j] at h1; dsimp [pentTerm] at h1
     refine mul_left_cancel₀ (r_n0 5 (2 * j.val)) ?_
     rw [h1, ← mul_assoc, gL, gL, ← r_ad, ← r_ad, rt_e hN]
     have hkv : ((2 * j.val + (f j).val) % 5) = (k₁ j).val := by
       simpa [val_add,
         val_mul] using congr_arg Fin.val (show 2 * j + f j = k₁ j by dsimp [f]; abel)
     obtain ⟨q, hq⟩ : (5 : ℤ) ∣ ((k₁ j).val : ℤ) - (2 * j.val + (f j).val) :=
       by have := j.isLt; have := (f j).isLt; have := (k₁ j).isLt; omega
     exact ⟨q, by push_cast; linear_combination 2 * (n : ℤ) * hq⟩
   rcases fin5_double_ortho f hfp hfm with hfc|hfi
   · set c := a + 2 * n * (f 0).val
     have hde : ∀ i, d i = if c ≤ 5 * n then c else 10 * n - c := fun i => by
       have hzi := hz_f i; rw [hfc i, gL, ← r_ad] at hzi; have := hd i; have := (f 0).isLt
       cases hs : σ i <;> simp only [hs, ↓reduceIte, false_eq_true, z, ← r_ng,
         rt_e hN] at hzi <;> rcases hzi with ⟨q, hq⟩
       · have dF : (a : ℤ) + 2 * n * (f 0).val = (c : ℤ) := by simp [c]
         have jM : c < 10 * n := by
           have := Nat.mul_le_mul_left (2 * n) (show (f 0).val ≤ 4 by omega)
           dsimp [c]; omega
         have hdz : (d i : ℤ) ≤ 5 * n := by exact_mod_cast le_trans (hd i).2 (by omega)
         have hcz : (c : ℤ) < 10 * n := by exact_mod_cast jM
         rw [dF] at hq; have : q = -1 := by
           push_cast at hq hdz hcz; have hm0 : (0 : ℤ) ≤ 10 * n := by positivity
           have := lt_of_mul_lt_mul_left (show 10 * (n : ℤ) * (-2) < 10 * n * q by linarith) hm0
           have := lt_of_mul_lt_mul_left (show 10 * (n : ℤ) * q < 10 * n * 0 by linarith) hm0
           omega
         subst this; push_cast at hq; split_ifs <;> omega
       · have dF : (a : ℤ) + 2 * n * (f 0).val = (c : ℤ) := by simp [c]
         have jM : c < 10 * n := by
           have := Nat.mul_le_mul_left (2 * n) (show (f 0).val ≤ 4 by omega)
           dsimp [c]; omega
         have hdz : (d i : ℤ) ≤ 5 * n := by exact_mod_cast le_trans (hd i).2 (by omega)
         have hcz : (c : ℤ) < 10 * n := by exact_mod_cast jM
         rw [dF] at hq; have : q = 0 := by
           push_cast at hq hdz hcz; have hm0 : (0 : ℤ) ≤ 10 * n := by positivity
           have := lt_of_mul_lt_mul_left (show 10 * (n : ℤ) * (-1) < 10 * n * q by linarith) hm0
           have := lt_of_mul_lt_mul_left (show 10 * (n : ℤ) * q < 10 * n * 1 by linarith) hm0
           omega
         subst this; push_cast at hq; split_ifs <;> omega
     exact fun j => (hde j).trans (hde 0).symm
   · exfalso
     have hs0 : ∑ j : Fin 5, (z j + (z j)⁻¹) = 0 := by
       have hre : ∀ j, z j + (z j)⁻¹ =
           (if σ j then z j else (z j)⁻¹) + cJ (if σ j then z j else (z j)⁻¹) :=
         fun j => by cases σ j <;> simp [z, r_cj, r_ng, add_comm]
       have hf0 : ∑ j : Fin 5, root 5 ((f j).val : ℤ) = 0 :=
         (sum_bijective f (Finite.injective_iff_bijective.mp hfi) _
           (fun k : Fin 5 => root 5 (k.val : ℤ)) fun _ => rfl).trans
           (by simpa using j8 1 (by omega))
       simp_rw [hre, hz_f, sum_add_distrib, ← map_sum, ← mul_sum, hf0, mul_zero,
         map_zero, add_zero]
     have hre := congr_arg Complex.re hs0; simp_rw [z, j9 hn, ← Complex.ofReal_sum] at hre
     simp only [zero_re, ofReal_re, Int.cast_natCast, ← mul_sum] at hre; linarith
private lemma fEs {m : ℕ} (hm : 1 ≤ m) (e : ℤ) :
   fdE m e ≤ 10 * m ∧
   (fdE m e : ℤ) % 2 = e % 2 ∧
   (1 ≤ fdE m e ∧ fdE m e ≤ 10 * m - 1 ↔ ¬ (10 * (m : ℤ)) ∣ e) ∧
   root (20 * m) (fdE m e : ℤ) + (root (20 * m) (fdE m e : ℤ))⁻¹ =
     root (20 * m) e + (root (20 * m) e)⁻¹ ∧
   cos (rp * (fdE m e : ℝ) / (10 * (m : ℝ))) = cos (rp * (e : ℝ) / (10 * (m : ℝ))) := by
 have hN : 0 < 20 * m := by omega
 set r : ℕ := (e % (20 * (m : ℤ))).toNat
 have hr_nn : 0 ≤ e % (20 * (m : ℤ)) := emod_nonneg e (by positivity)
 have hr_lt : e % (20 * (m : ℤ)) < 20 * (m : ℤ) := emod_lt_of_pos e (by positivity)
 have kC : (r : ℤ) = e % (20 * (m : ℤ)) := toNat_of_nonneg hr_nn
 have hfe : fdE m e = if r ≤ 10 * m then r else 20 * m - r := rfl
 have h1 : fdE m e ≤ 10 * m := by rw [hfe]; split_ifs <;> omega
 have hmd : e = (r : ℤ) + (20 * (m : ℤ)) * (e / (20 * (m : ℤ))) := by
   rw [kC]; exact (emod_add_mul_ediv e (20 * (m : ℤ))).symm
 have hev20 : ((20 * (m : ℤ)) * (e / (20 * (m : ℤ)))) % 2 = 0 :=
   Int.emod_eq_zero_of_dvd ⟨10 * (m : ℤ) * (e / (20 * (m : ℤ))), by ring1⟩
 have h2 : (fdE m e : ℤ) % 2 = e % 2 := by
   rw [hfe]; split_ifs <;> omega
 have h3 : 1 ≤ fdE m e ∧ fdE m e ≤ 10 * m - 1 ↔ ¬ (10 * (m : ℤ)) ∣ e := by
   set q₀ : ℤ := e / (20 * (m : ℤ)); rw [hfe]; constructor
   · rintro ⟨ha, hb⟩ ⟨q, hq⟩
     obtain ⟨u, hu⟩ : (10 * (m : ℤ)) ∣ (r : ℤ) := ⟨q - 2 * q₀, by linarith⟩
     have : 0 ≤ u ∧ u < 2 := ⟨nonneg_of_mul_nonneg_right (show 0 ≤ 10 * (m : ℤ) *
       u by linarith) (by positivity),
       lt_of_mul_lt_mul_left (show 10 * (m : ℤ) * u < 10 * (m : ℤ) *
       2 by linarith) (by positivity)⟩
     have : u = 0 ∨ u = 1 := by omega
     rcases this with rfl|rfl <;> (split_ifs at ha hb <;> omega)
   · intro hnd
     have hr0 : r ≠ 0 := fun h0 => hnd ⟨2 * q₀, by simp [h0] at hmd; linarith⟩
     have hr10 : r ≠ 10 * m := fun h10 => hnd ⟨2 * q₀ + 1, by push_cast [h10] at hmd; linarith⟩
     split_ifs <;> omega
 have h4 : root (20 * m) (fdE m e : ℤ) + (root (20 * m) (fdE m e : ℤ))⁻¹ =
     root (20 * m) e + (root (20 * m) e)⁻¹ := by
   have hmd := emod_add_mul_ediv e (20 * (m : ℤ))
   have hre : root (20 * m) (r : ℤ) = root (20 * m) e :=
     (rt_e hN _ _).mpr ⟨-(e / (20 * (m : ℤ))), by push_cast; linarith⟩
   rw [hfe]; split_ifs with hle
   · rw [hre]
   · have aB : root (20 * m) ((20 * m - r : ℕ) : ℤ) = (root (20 * m) (r : ℤ))⁻¹ := by
       rw [← r_ng]; refine (rt_e hN _ _).mpr ⟨1, by omega⟩
     rw [aB, inv_inv, add_comm, hre]
 have h5 : cos (rp * (fdE m e : ℝ) / (10 * (m : ℝ))) = cos (rp * (e : ℝ) / (10 * (m : ℝ))) := by
   have hc1 := j9 (show 1 ≤ 2 * m by omega) (fdE m e : ℤ)
   have hc2 := j9 (show 1 ≤ 2 * m by omega) e
   rw [show 10 * (2 * m) = 20 * m by ring1] at hc1 hc2
   rw [hc1, hc2] at h4
   have hre' : 2 * cos (rp * (fdE m e : ℝ) / (5 * ((2 * m : ℕ) : ℝ))) = 2 * cos (rp *
     (e : ℝ) / (5 * ((2 * m : ℕ) : ℝ))) := by exact_mod_cast h4
   have e1 : (5 : ℝ) * ((2 * m : ℕ) : ℝ) = 10 * (m : ℝ) := by push_cast; ring1
   rw [e1] at hre'; linarith
 exact ⟨h1, h2, h3, h4, h5⟩
private lemma fEe {m : ℕ} (e : ℤ) :
   (-10 * (m : ℤ) ≤ e → e ≤ 0 → fdE m e = (-e).toNat) ∧
   (0 ≤ e → e ≤ 10 * (m : ℤ) → fdE m e = e.toNat) ∧
   (10 * (m : ℤ) ≤ e → e ≤ 20 * (m : ℤ) → fdE m e = (20 * (m : ℤ) - e).toNat) := by
 refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
 · rcases eq_or_lt_of_le h2 with rfl|hlt
   · simp [fdE]
   · dsimp only [fdE]
     have dZ : e % (20 * (m : ℤ)) = e + 20 * (m : ℤ) := by
       rw [← Int.add_emod_right, emod_eq_of_lt (by omega) (by omega)]
     rw [dZ]; split_ifs <;> omega
 · rcases eq_or_lt_of_le h2 with rfl|hlt
   · rcases Nat.eq_zero_or_pos m with rfl|hm
     · simp [fdE]
     · dsimp only [fdE]
       rw [emod_eq_of_lt (by omega) (by omega)]; split_ifs <;> omega
   · dsimp only [fdE]
     rw [emod_eq_of_lt h1 (by omega)]; split_ifs <;> omega
 · rcases eq_or_lt_of_le h2 with rfl|hlt
   · simp [fdE]
   · dsimp only [fdE]
     rw [emod_eq_of_lt (by omega) hlt]; split_ifs <;> omega
private lemma diamTuple_valid {m : ℕ} (hm : 1 ≤ m) {s : ℤ}
   (hs_lo : -4 * (m : ℤ) < s) (hs_hi : s < 6 * (m : ℤ)) (gH : s % 2 = 0)
   (hs_nd : s ≠ -3 * (m : ℤ) ∧ s ≠ -(m : ℤ) ∧ s ≠ 3 * (m : ℤ) ∧ s ≠ 5 * (m : ℤ)) :
   IsSupportTuple (2 * m) (diamTuple m s) := by
 have hnd : ∀ j : Fin 5, ¬ (10 * (m : ℤ)) ∣ dRw m s j := by
   intro j; rcases hs_nd with ⟨n1, n2, n3, n4⟩
   rintro ⟨q, hq⟩
   have hbd : -2 < q ∧ q < 2 := by
     have hm0 : (0 : ℤ) ≤ 10 * m := by positivity
     fin_cases j <;> (dsimp [dRw] at hq; exact
       ⟨lt_of_mul_lt_mul_left (show 10 * (m : ℤ) * (-2) < 10 * m * q by linarith) hm0,
        lt_of_mul_lt_mul_left (show 10 * (m : ℤ) * q < 10 * m * 2 by linarith) hm0⟩)
   have hqc : q = -1 ∨ q = 0 ∨ q = 1 := by omega
   fin_cases j <;> (dsimp [dRw] at hq; rcases hqc with rfl|rfl|rfl <;> omega)
 refine ⟨fun j => ?_, ?_, ?_⟩
 · have sp := fEs hm (dRw m s j)
   have sp0 := fEs hm (dRw m s 0)
   refine ⟨(sp.2.2.1.mpr (hnd j)).1, ?_, ?_⟩
   · have hle : fdE m (dRw m s j) ≤ 10 * m - 1 := (sp.2.2.1.mpr (hnd j)).2
     exact le_trans hle (by omega)
   · have hpr : (dRw m s j - dRw m s 0) % 2 = 0 := by
       clear sp sp0 hnd hs_nd hs_lo hs_hi; rcases
         (by fin_cases j <;>
              simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;>
         (dsimp only [dRw, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]; omega)
     have p1 : (fdE m (dRw m s j) : ℤ) % 2 = dRw m s j % 2 := sp.2.1
     have p0 : (fdE m (dRw m s 0) : ℤ) % 2 = dRw m s 0 % 2 := sp0.2.1
     exact_mod_cast (show (fdE m (dRw m s j) : ℤ) % 2 = (fdE m (dRw m s 0) : ℤ) % 2 by omega)
 · rw [show 10 * (2 * m) = 20 * m by ring1]
   have hrew : ∀ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
         (root (20 * m) (diamTuple m s j : ℤ) + (root (20 * m) (diamTuple m s j : ℤ))⁻¹) =
       root (20 * m) (8 * (m : ℤ) * (j.val : ℤ) + dRw m s j) +
       root (20 * m) (8 * (m : ℤ) * (j.val : ℤ) - dRw m s j) := fun j => by
     rw [dm_e, (fEs hm (dRw m s j)).2.2.2.1]
     have hr5 : root 5 (2 * (j.val : ℤ)) = root (20 * m) (8 * (m : ℤ) * (j.val : ℤ)) := by
       rw [show 20 * m = (4 * m) * 5 by ring1,
         show 8 * (m : ℤ) * (j.val : ℤ) = ↑(4 * m) * (2 * (j.val : ℤ)) by push_cast; ring1]
       exact (rml (by omega : 4 * m ≠ 0) 5 _).symm
     rw [hr5, ← r_ng, mul_add, ← r_ad, ← r_ad]; rfl
   have aA : ∀ a b : ℤ, a - b = 10 * (m : ℤ) ∨ a - b = -10 * (m : ℤ) →
       root (20 * m) a + root (20 * m) b = 0 := fun a b h => by
     have ha : root (20 * m) a = -root (20 * m) b := by
       rw [show 20 * m = 2 * (10 * m) by ring1, ← r_ah (by omega : 0 < 10 * m)]
       refine (rt_e (by omega) _ _).mpr ?_
       rcases h with h|h
       · exact ⟨0, by push_cast; linarith⟩
       · exact ⟨-1, by push_cast; linarith⟩
     rw [ha, neg_add_cancel]
   rw [sum_univ_five]; simp only [hrew]
   simp only [dRw, val_zero, val_one, val_two, show (3 : Fin 5).val = 3 from rfl,
     show (4 : Fin 5).val = 4 from rfl,
     Nat.cast_zero, cast_one, cast_ofNat, cons_val_zero, cons_val_one,
     Matrix.cons_val]
   have p0 := aA (8 * m * 0 + 5 * m) (8 * m * 0 - 5 * m) (Or.inl (by ring1))
   have p1 := aA (8 * m * 1 + (-5 * m + s)) (8 * m * 2 - (3 * m - s)) (Or.inr (by ring1))
   have p2 := aA (8 * m * 2 + (3 * m - s)) (8 * m * 4 - (3 * m + s)) (Or.inr (by ring1))
   have p3 := aA (8 * m * 4 + (3 * m + s)) (8 * m * 3 - (-m - s)) (Or.inl (by ring1))
   have p4 := aA (8 * m * 3 + (-m - s)) (8 * m * 1 - (-5 * m + s)) (Or.inl (by ring1))
   linear_combination p0 + p1 + p2 + p3 + p4
 · have hden : (5 : ℝ) * ((2 * m : ℕ) : ℝ) = 10 * (m : ℝ) := by push_cast; ring1
   have hm' : (m : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega); simp_rw [hden, dm_e, (fEs hm _).2.2.2.2]
   rw [sum_univ_five]; change cos (rp * ↑(dRw m s 0) / (10 * ↑m)) +
     cos (rp * ↑(dRw m s 1) / (10 * ↑m)) +
     cos (rp * ↑(dRw m s 2) / (10 * ↑m)) +
     cos (rp * ↑(dRw m s 3) / (10 * ↑m)) +
     cos (rp * ↑(dRw m s 4) / (10 * ↑m)) > 0
   dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val]
   set α : ℝ := rp * ((s : ℝ) - (m : ℝ)) / (10 * (m : ℝ))
   have e0 : rp * ↑(5 * (m : ℤ)) / (10 * (m : ℝ)) = rp / 2 := by
     push_cast; field_simp; ring1
   have e1 : rp * ↑(-5 * (m : ℤ) + s) / (10 * (m : ℝ)) = α - 2 * rp / 5 := by
     dsimp [α]; push_cast; field_simp; ring1
   have e2 : rp * ↑(3 * (m : ℤ) - s) / (10 * (m : ℝ)) = rp / 5 - α := by
     dsimp [α]; push_cast; field_simp; ring1
   have e3 : rp * ↑(-(m : ℤ) - s) / (10 * (m : ℝ)) = -(α + rp / 5) := by
     dsimp [α]; push_cast; field_simp; ring1
   have e4 : rp * ↑(3 * (m : ℤ) + s) / (10 * (m : ℝ)) = α + 2 * rp / 5 := by
     dsimp [α]; push_cast; field_simp; ring1
   rw [e0, e1, e2, e3, e4, cos_pi_div_two, cos_neg,
     show rp / 5 - α = -(α - rp / 5) by ring1, cos_neg,
     cos_sub, cos_add, cos_sub, cos_add]
   obtain ⟨bG, hc25, _, _⟩ := g5; have heq : 0 + (cos α * cos (2 * rp / 5) +
         sin α * sin (2 * rp / 5)) +
       (cos α * cos (rp / 5) + sin α * sin (rp / 5)) +
       (cos α * cos (rp / 5) - sin α * sin (rp / 5)) +
       (cos α * cos (2 * rp / 5) - sin α * sin (2 * rp / 5)) =
       sqrt 5 * cos α := by
     rw [bG, hc25]; ring1
   rw [heq]
   refine mul_pos (sqrt_pos.mpr (by norm_num)) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
   · have : (-5 : ℝ) * (m : ℝ) < (s : ℝ) - (m : ℝ) := by
       have : -4 * (m : ℝ) < (s : ℝ) := by exact_mod_cast hs_lo
       linarith
     dsimp [α]; rw [lt_div_iff₀ (by positivity)]; linarith [mul_lt_mul_of_pos_left this pi_pos]
   · have : (s : ℝ) - (m : ℝ) < 5 * (m : ℝ) := by
       have : (s : ℝ) < 6 * (m : ℝ) := by exact_mod_cast hs_hi
       linarith
     dsimp [α]; rw [div_lt_iff₀ (by positivity)]; linarith [mul_lt_mul_of_pos_left this pi_pos]
private noncomputable def dCan (m : ℕ) : Finset ℤ :=
 (Icc (-4 * (m : ℤ) + 1) (6 * (m : ℤ) - 1)).filter (fun s =>
   s % 2 = 0 ∧ s ≠ -3 * (m : ℤ) ∧ s ≠ -(m : ℤ) ∧
   s ≠ 2 * (m : ℤ) ∧ s ≠ 3 * (m : ℤ) ∧ s ≠ 4 * (m : ℤ) ∧ s ≠ 5 * (m : ℤ))
private lemma dm5m {m : ℕ} (hm : 1 ≤ m) {s : ℤ} (hs : s ∈ dCan m)
   (j : Fin 5) :
   diamTuple m s j = 5 * m ↔ j = 0 ∨ (s = 0 ∧ j = 1) ∨ (s = -2 * (m : ℤ) ∧ j = 2) := by
 simp only [dCan, mem_filter, mem_Icc] at hs; obtain ⟨⟨hlo, hhi⟩, _, n1, n2, n3, n4, n5, n6⟩ := hs
 have fe := fEe (m := m); simp_rw [dm_e]
 rw [show ∀ a : ℕ, a = 5 * m ↔ (a : ℤ) = 5 * (m : ℤ) from fun a => by exact_mod_cast Iff.rfl]
 rcases (by fin_cases j <;>
             simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;>
   dsimp only [dRw, isValue, cons_val_zero, cons_val_one, Matrix.cons_val]
 · simp only [true_or, iff_true]; rw [(fe _).2.1 (by omega) (by omega), toNat_of_nonneg (by omega)]
 · have dL : ((1 : Fin 5) = 0 ∨ s = 0 ∧ (1 : Fin 5) = 1 ∨ s = -2 * (m : ℤ) ∧ (1 : Fin 5) = 2) ↔ s =
     0 := by simp
   rw [dL]; by_cases hle : -5 * (m : ℤ) + s ≤ 0
   · rw [(fe _).1 (by omega) hle, toNat_of_nonneg (by omega)]; omega
   · rw [(fe _).2.1 (by omega) (by omega), toNat_of_nonneg (by omega)]; omega
 · have dL : ((2 : Fin 5) = 0 ∨ s = 0 ∧ (2 : Fin 5) = 1 ∨ s = -2 * (m : ℤ) ∧ (2 : Fin 5) = 2) ↔ s =
     -2 * (m : ℤ) := by simp
   rw [dL]; by_cases hle : 3 * (m : ℤ) - s ≤ 0
   · rw [(fe _).1 (by omega) hle, toNat_of_nonneg (by omega)]; omega
   · rw [(fe _).2.1 (by omega) (by omega), toNat_of_nonneg (by omega)]; omega
 · have dL : ((3 : Fin 5) = 0 ∨ s = 0 ∧ (3 : Fin 5) = 1 ∨ s = -2 * (m : ℤ) ∧ (3 : Fin 5) = 2) ↔
     False := by simp
   rw [dL, iff_false]; by_cases hle : -(m : ℤ) - s ≤ 0
   · rw [(fe (-(m : ℤ) - s)).1 (by omega) hle, toNat_of_nonneg (by omega)]; omega
   · rw [(fe (-(m : ℤ) - s)).2.1 (by omega) (by omega), toNat_of_nonneg (by omega)]; omega
 · have dL : ((4 : Fin 5) = 0 ∨ s = 0 ∧ (4 : Fin 5) = 1 ∨ s = -2 * (m : ℤ) ∧ (4 : Fin 5) = 2) ↔
     False := by simp
   rw [dL, iff_false]; by_cases hle : 3 * (m : ℤ) + s ≤ 0
   · rw [(fe (3 * (m : ℤ) + s)).1 (by omega) hle, toNat_of_nonneg (by omega)]; omega
   · rw [(fe (3 * (m : ℤ) + s)).2.1 (by omega) (by omega), toNat_of_nonneg (by omega)]; omega
private lemma e9 {m : ℕ} (hm : 1 ≤ m) :
   InjOn (fun p : Fin 5 × ℤ => shiftTuple p.1 (diamTuple m p.2))
     ((univ : Finset (Fin 5)) ×ˢ dCan m : Set (Fin 5 × ℤ)) := by
 rintro ⟨k₁, s₁⟩ h₁ ⟨k₂, s₂⟩ h₂ heq
 have hs₁ : s₁ ∈ dCan m := by simpa using h₁
 have hs₂ : s₂ ∈ dCan m := by simpa using h₂
 clear h₁ h₂; rename' hs₁ => h₁, hs₂ => h₂
 have gA : ∀ j : Fin 5, diamTuple m s₁ (j + k₁) = diamTuple m s₂ (j + k₂) :=
   fun j => congr_fun heq j
 have pC : diamTuple m s₂ (-k₁ + k₂) = 5 * m := by
   rw [← gA (-k₁), neg_add_cancel]; exact (dm5m hm h₁ 0).mpr (Or.inl rfl)
 have kR : diamTuple m s₁ (-k₂ + k₁) = 5 * m := by
   rw [gA (-k₂), neg_add_cancel]; exact (dm5m hm h₂ 0).mpr (Or.inl rfl)
 have hk_eq : k₁ = k₂ := by
   rcases (dm5m hm h₂ _).mp pC with h|⟨rfl, h⟩|⟨rfl, h⟩
   · clear gA pC kR; fin_cases k₁ <;> fin_cases k₂ <;> first | rfl|cases h
   · have hk2 : -k₂ + k₁ = 4 := by clear gA pC kR; fin_cases k₁ <;> fin_cases k₂ <;>
       first | rfl|cases h
     rcases (dm5m hm h₁ _).mp kR with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> (rw [hk2] at h'; cases h')
   · have hk2 : -k₂ + k₁ = 3 := by
       have := congr_arg Fin.val h; rw [val_add, Fin.val_neg'] at this
       refine Fin.ext ?_; rw [val_add, Fin.val_neg']
       have := k₁.isLt; have := k₂.isLt; omega
     rcases (dm5m hm h₁ _).mp kR with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> (rw [hk2] at h'; cases h')
 subst hk_eq; have hd : ∀ j : Fin 5, diamTuple m s₁ j = diamTuple m s₂ j := fun j => by
   simpa using gA (j - k₁)
 have d1 := hd 1; have d4 := hd 4; simp only [dCan, mem_filter, mem_Icc] at h₁ h₂
 have fe := fEe (m := m); dsimp only [diamTuple, dRw, cons_val_one, Matrix.cons_val] at d1 d4
 change fdE m (-5 * ↑m + s₁) = fdE m (-5 * ↑m + s₂) at d1
 change fdE m (3 * ↑m + s₁) = fdE m (3 * ↑m + s₂) at d4
 have bA : ∀ x : ℤ, -10 * (m : ℤ) < x → x < 10 * (m : ℤ) →
     ((fdE m x : ℤ) = x ∨ (fdE m x : ℤ) = -x) := fun x ha hb => by
   rcases le_or_gt x 0 with h|h
   · right; rw [(fe x).1 (by omega) h]; omega
   · left; rw [(fe x).2.1 (by omega) (by omega)]; omega
 have v11 := bA (-5 * m + s₁) (by omega) (by omega)
 have v12 := bA (-5 * m + s₂) (by omega) (by omega)
 have v41 := bA (3 * m + s₁) (by omega) (by omega)
 have v42 := bA (3 * m + s₂) (by omega) (by omega)
 have d1' : (fdE m (-5 * ↑m + s₁) : ℤ) = (fdE m (-5 * ↑m + s₂) : ℤ) := by
   exact_mod_cast d1
 have d4' : (fdE m (3 * ↑m + s₁) : ℤ) = (fdE m (3 * ↑m + s₂) : ℤ) := by
   exact_mod_cast d4
 exact Prod.ext rfl (by omega)
private lemma e8 {m : ℕ} (hm : 1 ≤ m) {s : ℤ} (hs : s ∈ dCan m) :
   (InPentagonDisk (2 * m) (diamTuple m s) ↔ 0 ≤ s ∧ s < 2 * (m : ℤ)) ∧
   ¬ SDk (2 * m) (diamTuple m s) := by
 simp only [dCan, mem_filter, mem_Icc] at hs; have fe := fEe (m := m)
 have jP : ∀ x : ℤ, -10 * (m : ℤ) < x → x < 10 * (m : ℤ) →
     (fdE m x : ℤ) = if 0 ≤ x then x else -x := fun x ha hb => by
   split_ifs with h
   · rw [(fe x).2.1 h (by omega)]; omega
   · rw [(fe x).1 (by omega) (by omega)]; omega
 have v0 : (diamTuple m s 0 : ℤ) = 5 * m := by
   rw [dm_e]; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
   rw [jP _ (by omega) (by omega), if_pos (by omega)]
 have v1 : (diamTuple m s 1 : ℤ) = if 0 ≤ -5 * m + s then -5 * m + s else 5 * m - s := by
   rw [dm_e]; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
   rw [jP _ (by omega) (by omega)]
   split_ifs <;> ring1
 have v2 : (diamTuple m s 2 : ℤ) = if 0 ≤ 3 * m - s then 3 * m - s else s - 3 * m := by
   rw [dm_e]; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
   rw [jP _ (by omega) (by omega)]
   split_ifs <;> ring1
 have v3 : (diamTuple m s 3 : ℤ) = if 0 ≤ -(m : ℤ) - s then -(m : ℤ) - s else m + s := by
   rw [dm_e]; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
   rw [jP _ (by omega) (by omega)]
   split_ifs <;> ring1
 have v4 : (diamTuple m s 4 : ℤ) = if 0 ≤ 3 * m + s then 3 * m + s else -3 * m - s := by
   rw [dm_e]; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
   rw [jP _ (by omega) (by omega)]
   split_ifs <;> ring1
 refine ⟨⟨fun hp => ?_, fun ⟨h0, h2⟩ j => ?_⟩, fun hst => ?_⟩
 · have p0 := hp 0; have p1 := hp 1; have p2 := hp 2; have p3 := hp 3; have p4 := hp 4
   simp only [isValue, reduceAdd] at p0 p1 p2 p3 p4
   have q0 : (diamTuple m s 1 : ℤ) ≤ 9 * m ∧ (diamTuple m s 1 : ℤ) ≥ m ∧
       (diamTuple m s 0 : ℤ) + (diamTuple m s 1 : ℤ) ≤ 16 * m := by omega
   have q4 : (diamTuple m s 4 : ℤ) ≥ m ∧ (diamTuple m s 4 : ℤ) ≤ 9 * m := by omega
   have q2 : (diamTuple m s 2 : ℤ) + (diamTuple m s 3 : ℤ) ≥ 4 * m ∧
       |(diamTuple m s 2 : ℤ) - (diamTuple m s 3 : ℤ)| ≤ 4 * m := by
     rw [abs_le]; omega
   rw [v0, v1] at q0; rw [v4] at q4; rw [v2, v3] at q2; split_ifs at q0 q4 q2 <;> omega
 · rw [if_neg (by omega)] at v1
   rw [if_pos (by omega)] at v2; rw [if_neg (by omega)] at v3; rw [if_pos (by omega)] at v4
   have hz : ∀ a b : ℕ, (4 * m ≤ a + b ∧ a ≤ b + 4 * m ∧ b ≤ a + 4 * m ∧ a + b ≤ 16 * m) ↔
     (4 * (m : ℤ) ≤ (a : ℤ) + b ∧ (a : ℤ) ≤ b + 4 * m ∧ (b : ℤ) ≤ a + 4 * m ∧ (a : ℤ) + b ≤ 16 *
       m) :=
     fun a b => by zify
   rw [show 2 * (2 * m) = 4 * m by ring1, show 8 * (2 * m) = 16 * m by ring1, hz]
   rcases (by fin_cases j <;>
               simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;>
     (simp only [isValue, reduceAdd, zero_add, v0, v1, v2, v3, v4]; omega)
 · dsimp [SDk] at hst
   have p0 := hst 0; have p3 := hst 3; simp only [isValue, reduceAdd] at p0 p3
   have q0 : 8 * (m : ℤ) ≤ (diamTuple m s 0 : ℤ) + (diamTuple m s 2 : ℤ) ∧
       (diamTuple m s 0 : ℤ) + (diamTuple m s 2 : ℤ) ≤ 12 * (m : ℤ) := by omega
   have q3 : 8 * (m : ℤ) ≤ (diamTuple m s 3 : ℤ) + (diamTuple m s 0 : ℤ) ∧
       (diamTuple m s 3 : ℤ) + (diamTuple m s 0 : ℤ) ≤ 12 * (m : ℤ) := by omega
   rw [v0, v2] at q0; rw [v0, v3] at q3; split_ifs at q0 q3 <;> omega
private lemma k8 {n : ℕ} (k : Fin 5) (d : Fin 5 → ℕ) :
   IsSupportTuple n (shiftTuple k d) ↔ IsSupportTuple n d := by
 have bM : Bijective (fun j : Fin 5 => j + k) :=
   ⟨fun a b h => add_right_cancel h, fun y => ⟨y - k, sub_add_cancel y k⟩⟩
 suffices hdir : ∀ (k : Fin 5) (d : Fin 5 → ℕ),
     IsSupportTuple n d → IsSupportTuple n (shiftTuple k d) from
   ⟨fun h => by simpa [sh_a, k9] using hdir (-k) _ h, hdir k d⟩
 intro k d ⟨hd, hsum, aE⟩
 refine ⟨fun j => ⟨(hd (j + k)).1, (hd (j + k)).2.1,
   (hd (j + k)).2.2.trans (hd (0 + k)).2.2.symm⟩, ?_, ?_⟩
 · have aP : ∀ j : Fin 5, root 5 (2 * ((j + k).val : ℤ)) =
       root 5 (2 * (k.val : ℤ)) * root 5 (2 * (j.val : ℤ)) := fun j => by
     rw [← r_ad]; refine (rt_e (by norm_num) _ _).mpr ?_
     rw [val_add]; have := j.isLt; have := k.isLt
     obtain ⟨q, hq⟩ : (5 : ℤ) ∣ (((j.val + k.val) % 5 : ℕ) : ℤ) - ((j.val : ℤ) + (k.val : ℤ)) :=
       by omega
     exact ⟨2 * q, by push_cast at hq ⊢; linarith⟩
   have hs : root 5 (2 * (k.val : ℤ)) * (∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
       (root (10 * n) (shiftTuple k d j : ℤ) + (root (10 * n) (shiftTuple k d j : ℤ))⁻¹)) = 0 := by
     rw [mul_sum]; have : ∀ j : Fin 5, root 5 (2 * (k.val : ℤ)) * (root 5 (2 * (j.val : ℤ)) *
         (root (10 * n) (d (j + k) : ℤ) + (root (10 * n) (d (j + k) : ℤ))⁻¹)) =
         root 5 (2 * ((j + k).val : ℤ)) *
         (root (10 * n) (d (j + k) : ℤ) + (root (10 * n) (d (j + k) : ℤ))⁻¹) := fun j => by
       rw [← mul_assoc, aP]
     dsimp only [shiftTuple]; simp_rw [this]; exact (Equiv.sum_comp (addRight k)
       (fun i => root 5 (2 * (i.val : ℤ)) *
         (root (10 * n) (d i : ℤ) + (root (10 * n) (d i : ℤ))⁻¹))).trans hsum
   exact (mul_eq_zero.mp hs).resolve_left (r_n0 _ _)
 · dsimp only [shiftTuple]
   have := Equiv.sum_comp (addRight k)
     (fun i => cos (rp * (d i : ℝ) / (5 * (n : ℝ))))
   dsimp only [coe_addRight] at this; rwa [this]
private lemma zp {m : ℕ} (hm : 1 ≤ m) {s : ℤ}
   (hr : -4 * (m : ℤ) ≤ s ∧ s < 16 * (m : ℤ))
   (hc : 0 < cos (rp * ((s : ℝ) - (m : ℝ)) / (10 * (m : ℝ)))) :
   s < 6 * (m : ℤ) ∧ -4 * (m : ℤ) < s := by
 have hm' : (m : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega); have hne4 : s ≠ -4 * (m : ℤ) := fun h => by
   rw [h, show rp * (((-4 * (m : ℤ) : ℤ) : ℝ) - m) / (10 * m) = -(rp / 2) by
     push_cast; field_simp; ring1, cos_neg, cos_pi_div_two] at hc; linarith
 refine ⟨?_, by omega⟩; by_contra hge
 set θ := rp * ((s : ℝ) - m) / (10 * m); have hlo : rp / 2 ≤ θ := by
   dsimp [θ]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
   have h6 : 6 * (m : ℝ) ≤ s := by exact_mod_cast (show 6 * (m : ℤ) ≤ s by omega)
   have : 5 * (m : ℝ) ≤ (s : ℝ) - m := by linarith
   linarith [mul_le_mul_of_nonneg_left this pi_pos.le]
 have hhi : θ ≤ 3 * rp / 2 := by
   dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   have h6 : (s : ℝ) ≤ 16 * m := by exact_mod_cast (show s ≤ 16 * (m : ℤ) by omega)
   have : (s : ℝ) - m ≤ 15 * (m : ℝ) := by linarith
   linarith [mul_le_mul_of_nonneg_left this pi_pos.le]
 have hle0 : cos θ ≤ 0 := by
   by_cases hp : θ ≤ rp
   · rw [← cos_pi_div_two]
     exact strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by linarith, hp⟩ hlo
   · rw [← cos_two_pi_sub, ← cos_pi_div_two]
     exact strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
       ⟨by linarith, by linarith⟩ (by linarith)
 linarith
private lemma zo {m : ℕ} (hm : 1 ≤ m) {d : Fin 5 → ℕ}
   (k : Fin 5) (s : ℤ) (hs_lo : -4 * (m : ℤ) < s) (hs_hi : s < 6 * (m : ℤ)) (gH : s % 2 = 0)
   (hbd : ∀ j, 1 ≤ shiftTuple k (diamTuple m s) j ∧ shiftTuple k (diamTuple m s) j ≤ 10 * m - 1)
   (bE : d = shiftTuple k (diamTuple m s)) :
   ∃ (k' : Fin 5), ∃ s' ∈ dCan m, d = shiftTuple k' (diamTuple m s') := by
 subst bE; have hnd : ∀ j : Fin 5, ¬ (10 * (m : ℤ)) ∣ dRw m s j := fun j =>
   (fEs hm (dRw m s j)).2.2.1.mp (by
     have := hbd (j - k); dsimp [shiftTuple] at this
     rwa [sub_add_cancel, dm_e] at this)
 have n1 : s ≠ -3 * m := fun h => hnd 4 ⟨0, by dsimp [dRw]; omega⟩
 have n2 : s ≠ -(m : ℤ) := fun h => hnd 3 ⟨0, by dsimp [dRw]; omega⟩
 have n4 : s ≠ 3 * m := fun h => hnd 2 ⟨0, by dsimp [dRw]; omega⟩
 have n6 : s ≠ 5 * m := fun h => hnd 1 ⟨0, by dsimp [dRw]; omega⟩
 have fe := fEe (m := m)
 by_cases h2m : s = 2 * m
 · subst h2m
   have heq : diamTuple m (2 * m) = shiftTuple 1 (diamTuple m 0) := by
     funext j; fin_cases j <;>
       (apply (Nat.cast_inj (R := ℤ)).mp; dsimp only [shiftTuple]; simp_rw [dm_e]; dsimp only [dRw,
       zero_eta, mk_one, reduceFinMk, isValue, reduceAdd, cons_val_zero, cons_val_one,
       Matrix.cons_val])
     · rw [(fe _).2.1 (by omega) (by omega), (fe _).1 (by omega) (by omega),
                                                                      toNat_of_nonneg
         (by omega), toNat_of_nonneg (by omega)]; omega
     · rw [(fe _).1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                      toNat_of_nonneg
         (by omega), toNat_of_nonneg (by omega)]; omega
     · rw [(fe _).2.1 (by omega) (by omega), (fe _).1 (by omega) (by omega),
                                                                      toNat_of_nonneg
         (by omega), toNat_of_nonneg (by omega)]; omega
     · rw [(fe _).1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                      toNat_of_nonneg
         (by omega), toNat_of_nonneg (by omega)]; omega
     · rw [(fe _).2.1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                        toNat_of_nonneg
         (by omega), toNat_of_nonneg (by omega)]; omega
   refine ⟨k + 1, 0, ?_, by rw [heq, sh_a]⟩
   simp only [dCan, mem_filter, mem_Icc]; omega
 · by_cases h4m : s = 4 * m
   · subst h4m
     have heq : diamTuple m (4 * m) = shiftTuple 2 (diamTuple m (-2 * m)) := by
       funext j; fin_cases j <;>
         (apply (Nat.cast_inj (R :=
         ℤ)).mp; dsimp only [shiftTuple]; simp_rw [dm_e]; dsimp only [dRw, zero_eta, mk_one,
         reduceFinMk, isValue, reduceAdd, cons_val_zero, cons_val_one, Matrix.cons_val])
       · rw [(fe _).2.1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                          toNat_of_nonneg
           (by omega), toNat_of_nonneg (by omega)]; omega
       · rw [(fe _).1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                        toNat_of_nonneg
           (by omega), toNat_of_nonneg (by omega)]; omega
       · rw [(fe _).1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                        toNat_of_nonneg
           (by omega), toNat_of_nonneg (by omega)]; omega
       · rw [(fe _).1 (by omega) (by omega), (fe _).2.1 (by omega) (by omega),
                                                                        toNat_of_nonneg
           (by omega), toNat_of_nonneg (by omega)]; omega
       · rw [(fe _).2.1 (by omega) (by omega), (fe _).1 (by omega) (by omega),
                                                                        toNat_of_nonneg
           (by omega), toNat_of_nonneg (by omega)]; omega
     refine ⟨k + 2, -2 * m, ?_, by rw [heq, sh_a]⟩
     simp only [dCan, mem_filter, mem_Icc]; omega
   · refine ⟨k, s, ?_, rfl⟩
     simp only [dCan, mem_filter, mem_Icc]; omega
private lemma oMm {n m : ℕ} (hm : 1 ≤ m) (hnm : n = 2 * m) {d : Fin 5 → ℕ}
   (hsum : ∑ j : Fin 5,
     root 5 (2 * (j.val : ℤ)) * (root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹) = 0)
   (aE : 0 < ∑ j : Fin 5, cos (rp * (d j : ℝ) / (5 * (n : ℝ))))
   (aG : ∀ j : Fin 5, ∃ c : ℕ, (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9) ∧ d j = c * m) :
   (∃ d₀ ≤ (5 * n - 1) / 2, ∀ j, d j = d₀) ∨
   (∃ (m' : ℕ) (k : Fin 5), ∃ s ∈ dCan m', n = 2 * m' ∧ d = shiftTuple k (diamTuple m' s)) := by
 have hn : 1 ≤ n := by omega
 have fe := fEe (m := m)
 choose c hc hdc using aG
 let r : Fin 5 → ℕ := fun j => 3 * c j
 have hr1 : ∀ j, 1 ≤ r j ∧ r j ≤ 29 :=
   fun j => by dsimp only [r]; rcases hc j with h|h|h|h|h <;> omega
 have hrt : ∀ j, root (10 * n) (d j : ℤ) = root 60 (r j : ℤ) := fun j => by
   rw [hdc j, hnm, show 10 * (2 * m) = m * 20 by ring1,
                                                  show ((c j * m : ℕ) : ℤ) = (m : ℤ) *
     c j by push_cast; ring1,
     rml (by omega : m ≠ 0) 20 (c j : ℤ)]
   simpa [r] using (rml (by norm_num : 3 ≠ 0) 20 (c j : ℤ)).symm
 have hs60 : ∑ x : TenIdx, pentTerm (fun j => root 60 (r j : ℤ)) x = 0 := by
   simpa only [sum_prod_type, sum_bool, pentTerm, ↓reduceIte, false_eq_true, ← mul_add,
     hrt] using hsum
 have hfb := exp60_fiber_coords hr1 hs60
 have h1 : ∀ t < 5, (∑ j, jT_ u1_ j (r j) t) = ∑ j, jT_ u1_ j (r j) 0 := fun t ht => by
   have p : ∀ a, u1_ (a + 12) = u1_ a := fun a => by dsimp [u1_]; rw [add_mod_right]
   rw [← fejC hr1 p t, ← fejC hr1 p 0]; exact hfb u1_ (by simp) t ht
 have h3 : ∀ t < 5, (∑ j, jT_ u3_ j (r j) t) = ∑ j, jT_ u3_ j (r j) 0 := fun t ht => by
   have p : ∀ a, u3_ (a + 12) = u3_ a := fun a => by dsimp [u3_]; rw [add_mod_right]
   rw [← fejC hr1 p t, ← fejC hr1 p 0]; exact hfb u3_ (by simp) t ht
 have hr3 : ∀ j, r j = 3 ∨ r j = 9 ∨ r j = 15 ∨ r j = 21 ∨ r j = 27 := fun j => by
   dsimp [r]; rcases hc j with h|h|h|h|h <;> omega
 have d6 : ∀ t < 5, (∑ j : Fin 5, (jT_ u1_ j (r j) t + 2 * jT_ u3_ j (r j) t)) =
     ∑ j : Fin 5, (jT_ u1_ j (r j) 0 + 2 * jT_ u3_ j (r j) 0) := fun t ht => by
   simp_rw [sum_add_distrib, ← mul_sum, ← h1 t ht, ← h3 t ht]
 have dV : ∀ j, cos (rp * (d j : ℝ) / (5 * (n : ℝ))) = cos (rp * (c j : ℝ) / 10) := fun j => by
   rw [hdc j, hnm]; congr 1; push_cast; have : (m : ℝ) ≠ 0 := by positivity
   field_simp; ring1
 have hcp : 0 < ∑ j : Fin 5, cos (rp * (c j : ℝ) / 10) := by simpa [dV] using aE
 have hcn : ∀ u : ℕ, 5 ≤ u → u ≤ 10 → cos (rp * (u : ℝ) / 10) ≤ 0 := fun u h5 h10 => by
   rw [← cos_pi_div_two]; exact strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
     ⟨by positivity, (div_le_iff₀ (by norm_num)).mpr (by
           exact mul_le_mul_of_nonneg_left (by exact_mod_cast h10) pi_pos.le)⟩
     ((div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by
       linarith [mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ u by exact_mod_cast h5) pi_pos.le]))
 have hcs : ∀ u : ℕ, u ≤ 10 → cos (rp * ((10 - u : ℕ) : ℝ) / 10) =
     -cos (rp * (u : ℝ) / 10) := fun u hu => by
   rw [Nat.cast_sub hu, show rp * ((10 : ℕ) - (u : ℝ)) / 10 = rp - rp * u / 10 by push_cast; ring1,
                                                                                   cos_pi_sub]
 have dQ : ∀ k : Fin 5, (∑ j : Fin 5, cos (rp * (c (j + k) : ℝ) / 10)) =
     ∑ j : Fin 5, cos (rp * (c j : ℝ) / 10) := fun k =>
   sum_equiv ⟨fun j => j + k, fun j => j - k, fun j => by simp,
                                                           fun j => by simp⟩ _ _ (fun _ => rfl)
 have hcr : ∀ j u, r j = 3 * u → c j = u := fun j u h => by dsimp [r] at h; omega
 have c7 : ∀ u : ℕ, u ≤ 10 → fdE m ((u : ℤ) * m) = u * m ∧ fdE m (-((u : ℤ) * m)) = u * m :=
   fun u hu => have h1 : (0 : ℤ) ≤ (u : ℤ) * m := by positivity
     have h2 : (u : ℤ) * m ≤ 10 * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
       (by positivity)
     ⟨by rw [(fEe _).2.1 h1 h2, show (u : ℤ) * m = (u * m : ℕ) by push_cast; rfl,
                                                                   Int.toNat_natCast],
      by rw [(fEe _).1 (by linarith) (by linarith), neg_neg,
                                          show (u : ℤ) * m = (u * m : ℕ) by push_cast; rfl,
        Int.toNat_natCast]⟩
 rcases oM3 hr3 d6 with hcc|⟨k, hk|hk⟩|⟨k, hk|hk|hk|hk⟩
 · have hc0 : c 0 < 5 := by
     by_contra hge; have := hc 0; have := hcn (c 0) (by omega) (by omega)
     have hce : ∀ j, c j = c 0 := fun j => hcr j (c 0) (hcc j)
     simp only [hce, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcp; linarith
   exact Or.inl ⟨d 0, by rw [hdc 0, hnm]; rcases hc 0 with h|h|h|h|h <;> (rw [h]; omega),
                          fun j => by rw [hdc j, hdc 0, hcr j (c 0) (hcc j)]⟩
 · exfalso; rw [← dQ k, sum_univ_five] at hcp
   have e0 := hcr _ 1 (hk 0); have e1 := hcr _ 3 (hk 1); have e2 := hcr _ 7 (hk 2)
   have e3 := hcr _ 9 (hk 3); have e4 := hcr _ 5 (hk 4)
   simp only [e0, e1, e2, e3, e4, show (7:ℕ)=10-3 from rfl, show (9:ℕ)=10-1 from rfl,
     hcs 3 (by omega), hcs 1 (by omega)] at hcp
   have := hcn 5 (by omega) (by omega)
   have : cos (rp * (5:ℕ) / 10) = 0 := by rw [show rp * (5:ℕ) / 10 = rp / 2 by push_cast; ring1,
                                                                                cos_pi_div_two]
   push_cast at this hcp; linarith
 · exfalso; rw [← dQ k, sum_univ_five] at hcp
   have e0 := hcr _ 9 (hk 0); have e1 := hcr _ 7 (hk 1); have e2 := hcr _ 3 (hk 2)
   have e3 := hcr _ 1 (hk 3); have e4 := hcr _ 5 (hk 4)
   simp only [e0, e1, e2, e3, e4, show (7:ℕ)=10-3 from rfl, show (9:ℕ)=10-1 from rfl,
     hcs 3 (by omega), hcs 1 (by omega)] at hcp
   have : cos (rp * (5:ℕ) / 10) = 0 := by rw [show rp * (5:ℕ) / 10 = rp / 2 by push_cast; ring1,
                                                                                cos_pi_div_two]
   push_cast at this hcp; linarith
 · refine Or.inr ⟨m, 3 - k, 0, by simp only [dCan, mem_filter, mem_Icc]; omega, hnm,
                                   funext fun j => ?_⟩
   dsimp only [shiftTuple]; rw [dm_e, hdc j]; have hk' := hk (j - k); rw [sub_add_cancel] at hk'
   rw [hcr j (r j / 3) (by rw [hk']; generalize j - k = i; fin_cases i <;> norm_num), hk']
   rw [show j + (3 - k) = j - k + 3 by abel]; generalize j - k = i
   rcases (by fin_cases i <;>
               simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl|rfl
   all_goals dsimp only [isValue, reduceAdd, dRw, cons_val_zero, cons_val_one, Matrix.cons_val]
   all_goals first
     | simpa using (c7 3 (by omega)).2.symm | simpa using (c7 1 (by omega)).2.symm
     | simpa using (c7 3 (by omega)).1.symm | simpa using (c7 5 (by omega)).1.symm
     | simpa using (c7 5 (by omega)).2.symm
 · exfalso; rw [← dQ k, sum_univ_five] at hcp
   have := hcn (c (0+k)) (by have := hcr _ 9 (hk 0); omega) (by have := hcr _ 9 (hk 0); omega)
   have := hcn (c (1+k)) (by have := hcr _ 7 (hk 1); omega) (by have := hcr _ 7 (hk 1); omega)
   have := hcn (c (2+k)) (by have := hcr _ 5 (hk 2); omega) (by have := hcr _ 5 (hk 2); omega)
   have := hcn (c (3+k)) (by have := hcr _ 5 (hk 3); omega) (by have := hcr _ 5 (hk 3); omega)
   have := hcn (c (4+k)) (by have := hcr _ 7 (hk 4); omega) (by have := hcr _ 7 (hk 4); omega)
   linarith
 · refine Or.inr ⟨m, 3 - k, -2 * m, by simp only [dCan, mem_filter, mem_Icc]; omega, hnm,
                                        funext fun j => ?_⟩
   dsimp only [shiftTuple]; rw [dm_e, hdc j]; have hk' := hk (j - k); rw [sub_add_cancel] at hk'
   rw [hcr j (r j / 3) (by rw [hk']; generalize j - k = i; fin_cases i <;> norm_num), hk']
   rw [show j + (3 - k) = j - k + 3 by abel]; generalize j - k = i
   rcases (by fin_cases i <;>
               simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl|rfl
   all_goals dsimp only [isValue, reduceAdd, dRw, cons_val_zero, cons_val_one, Matrix.cons_val]
   all_goals first
     | (rw [show -(m : ℤ) - -2 * m = (1 : ℤ) * m by ring1]; exact (c7 1 (by omega)).1.symm)
     | (rw [show 3 * (m : ℤ) + -2 * m = (1 : ℤ) * m by ring1]; exact (c7 1 (by omega)).1.symm)
     | exact (c7 5 (by omega)).1.symm
     | (rw [show -5 * (m : ℤ) + -2 * m = -((7 : ℤ) * m) by ring1]; exact (c7 7 (by omega)).2.symm)
     | (rw [show 3 * (m : ℤ) - -2 * m = (5 : ℤ) * m by ring1]; exact (c7 5 (by omega)).1.symm)
 · exfalso; rw [← dQ k, sum_univ_five] at hcp
   have := hcn 9 (by omega) (by omega); have := hcn 5 (by omega) (by omega)
   have e0 := hcr _ 9 (hk 0); have e1 := hcr _ 9 (hk 1); have e2 := hcr _ 5 (hk 2)
   have e3 := hcr _ 3 (hk 3); have e4 := hcr _ 5 (hk 4)
   simp only [e0, e1, e2, e3, e4] at hcp
   have h93 : cos (rp * (9:ℕ) / 10) + cos (rp * (3:ℕ) / 10) ≤ 0 := by
     have h9 := hcs 1 (by omega); norm_num at h9 ⊢; rw [h9]
     have : cos (rp * (3:ℕ) / 10) ≤ cos (rp * (1:ℕ) / 10) :=
       strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
         ⟨by positivity, by push_cast; linarith [pi_pos]⟩ (by push_cast; linarith [pi_pos])
     push_cast at this ⊢; rw [mul_one] at this; linarith
   have := hcn 9 (by omega) (by omega); have := hcn 5 (by omega) (by omega)
   push_cast at *; linarith
private lemma DP {m : ℕ} (hm : 1 ≤ m) (e : ℤ) : fdE m (-e) = fdE m e := by
 dsimp only [fdE]; by_cases h0 : (20 * (m : ℤ)) ∣ e
 · rw [Int.neg_emod, if_pos h0, Int.emod_eq_zero_of_dvd h0]
 · rw [Int.neg_emod, if_neg h0, Int.natAbs_of_nonneg (by omega : (0 : ℤ) ≤ 20 * m)]
   have := emod_nonneg e (by omega : (20 * (m : ℤ)) ≠ 0)
   have := emod_lt_of_pos e (by omega : (0 : ℤ) < 20 * m)
   have : 0 < e % (20 * m) := by by_contra h; exact h0 (Int.dvd_iff_emod_eq_zero.mpr (by omega))
   split_ifs <;> omega
private lemma zF {b : Fin 4 → Fin 5} (hi : Injective b) (h0 : b 0 = 1)
   (hn : ∀ r, b r ≠ 0) (hb : b 0 + b 2 = b 1 + b 3) :
   b 2 = 4 ∧ (b 1 = 2 ∧ b 3 = 3 ∨ b 1 = 3 ∧ b 3 = 2) := by
 have d : ∀ x y : Fin 4, x.val ≠ y.val → (b x).val ≠ (b y).val :=
   fun x y h => val_ne_of_ne (hi.ne (Fin.ne_of_val_ne h))
 have z : ∀ r : Fin 4, (b r).val ≠ 0 := fun r => val_ne_of_ne (hn r)
 have hv : ((b 0).val + (b 2).val) % 5 = ((b 1).val + (b 3).val) % 5 := by
   simpa [val_add] using congr_arg Fin.val hb
 have := d 1 0 (by norm_num); have := d 2 0 (by norm_num); have := d 3 0 (by norm_num)
 have := d 1 2 (by norm_num); have := d 1 3 (by norm_num); have := d 2 3 (by norm_num)
 have := z 1; have := z 2; have := z 3; have := congr_arg Fin.val h0
 have := (b 1).isLt; have := (b 2).isLt; have := (b 3).isLt; simp only [ext_iff]
 change (b 2).val = 4 ∧ ((b 1).val = 2 ∧ (b 3).val = 3 ∨ (b 1).val = 3 ∧ (b 3).val = 2); omega
private lemma e7 {n m : ℕ} (hm : 1 ≤ m) (hnm : n = 2 * m) {d : Fin 5 → ℕ}
   (hd : ∀ j, 1 ≤ d j ∧ d j ≤ 5 * n - 1 ∧ d j % 2 = d 0 % 2)
   (aE : 0 < ∑ j : Fin 5, cos (rp * (d j : ℝ) / (5 * (n : ℝ))))
   (j0 : Fin 5) (eB : d j0 = 5 * m) (s0 : ℤ) (bE : d = shiftTuple (-j0) (diamTuple m s0)) :
   ∃ k : Fin 5, ∃ s ∈ dCan m, d = shiftTuple k (diamTuple m s) := by
 set s : ℤ := (s0 + 4 * m) % (20 * m) - 4 * m; have gG : -4 * (m : ℤ) ≤ s ∧ s < 16 * (m : ℤ) := by
   have := emod_nonneg (s0 + 4 * (m : ℤ)) (by omega : (20 * (m : ℤ)) ≠ 0)
   have := emod_lt_of_pos (s0 + 4 * (m : ℤ)) (by positivity : (0 : ℤ) < 20 * m); omega
 have jF : diamTuple m s0 = diamTuple m s := by
   set q := (s0 + 4 * (m : ℤ)) / (20 * m); have hq : s0 - s = q * (20 * m) := by
     dsimp [s, q]; linarith [emod_add_mul_ediv (s0 + 4 * (m : ℤ)) (20 * m)]
   funext j; simp only [dm_e, fdE]
   have hrm : dRw m s0 j % (20 * m) = dRw m s j % (20 * m) := by
     rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
       rfl|rfl|rfl|rfl|rfl
     · rfl
     · rw [show dRw m s0 1 = dRw m s 1 + q * (20 * m) by dsimp [dRw]; linarith,
         add_mul_emod_self_right]
     · rw [show dRw m s0 2 = dRw m s 2 + (-q) * (20 * m) by dsimp [dRw]; linarith,
         add_mul_emod_self_right]
     · rw [show dRw m s0 3 = dRw m s 3 + (-q) * (20 * m) by dsimp [dRw]; linarith,
         add_mul_emod_self_right]
     · rw [show dRw m s0 4 = dRw m s 4 + q * (20 * m) by dsimp [dRw]; linarith,
         add_mul_emod_self_right]
   rw [hrm]
 rw [jF] at bE; have aW : 0 < cos (rp * ((s : ℝ) - m) / (10 * m)) := by
   have hp' := aE; rw [bE, hnm] at hp'; dsimp only [shiftTuple] at hp'
   have hsc := Equiv.sum_comp (addRight (-j0))
     (fun i => cos (rp * (diamTuple m s i : ℝ) / (5 * ((2 * m : ℕ) : ℝ))))
   dsimp only [coe_addRight] at hsc; rw [hsc] at hp'
   have hm' : (m : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
   simp_rw [show (5 : ℝ) * (2 * m : ℕ) = 10 * (m : ℝ) by push_cast; ring1,
     dm_e, (fEs hm _).2.2.2.2] at hp'
   set α : ℝ := rp * ((s : ℝ) - m) / (10 * m); obtain ⟨bG, hc25, _, _⟩ := g5
   rw [sum_univ_five] at hp'; dsimp only [dRw, cons_val_zero, cons_val_one, Matrix.cons_val] at hp'
   rw [show rp * ↑(5 * (m : ℤ)) / (10 * (m : ℝ)) = rp / 2 by push_cast; field_simp; ring1,
       show rp * ↑(-5 * (m : ℤ) + s) / (10 * (m : ℝ)) = α - 2 * rp / 5 by
         dsimp [α]; push_cast; field_simp; ring1,
       show rp * ↑(3 * (m : ℤ) - s) / (10 * (m : ℝ)) = -(α - rp / 5) by
         dsimp [α]; push_cast; field_simp; ring1,
       show rp * ↑(-(m : ℤ) - s) / (10 * (m : ℝ)) = -(α + rp / 5) by
         dsimp [α]; push_cast; field_simp; ring1,
       show rp * ↑(3 * (m : ℤ) + s) / (10 * (m : ℝ)) = α + 2 * rp / 5 by
         dsimp [α]; push_cast; field_simp; ring1,
       cos_pi_div_two, cos_neg, cos_neg,
       cos_sub, cos_sub, cos_add, cos_add, bG, hc25] at hp'
   exact pos_of_mul_pos_right (show 0 < sqrt 5 * cos α by linarith) (Real.sqrt_nonneg 5)
 have hlt6 := zp hm gG aW; have gH : s % 2 = 0 := by
   have hp : (d j0 : ℤ) % 2 = (d (1 + j0) : ℤ) % 2 :=
     by exact_mod_cast (hd j0).2.2.trans (hd (1 + j0)).2.2.symm
   have f1 := (fEs hm (dRw m s 1)).2.1; rw [show fdE m (dRw m s 1) = d (1 + j0) by
     rw [bE]; simp [shiftTuple, dm_e]] at f1
   rw [eB, f1] at hp; dsimp [dRw] at hp; omega
 exact zo hm (-j0) s hlt6.2 hlt6.1 gH
   (fun j => by rw [← bE]; have := hd j; omega) bE
private lemma fiveTwoCycles_classify {n : ℕ} (hn : 1 ≤ n) {d : Fin 5 → ℕ}
   (hd : ∀ j, 1 ≤ d j ∧ d j ≤ 5 * n - 1 ∧ d j % 2 = d 0 % 2)
   (aE : 0 < ∑ j : Fin 5, cos (rp * (d j : ℝ) / (5 * (n : ℝ))))
   (h25 : IsFiveTwoCycles (fun j => root (10 * n) (d j : ℤ))) :
   (∃ d₀ ∈ Icc 1 ((5 * n - 1) / 2), d = fun _ => d₀) ∨
   (n % 2 = 0 ∧ ∃ k : Fin 5, ∃ s ∈ dCan (n / 2), d = shiftTuple k (diamTuple (n / 2) s)) := by
 obtain ⟨τ, hne, aI, aA⟩ := h25; have hN : 0 < 10 * n := by omega
 let sgn : TenIdx → ℤ := fun x => if x.2 then (d x.1 : ℤ) else -(d x.1 : ℤ)
 have mW : ∀ x, sgn (flip x) = -sgn x := fun ⟨j, b⟩ => by cases b <;> simp [flip, sgn]
 have mA : ∀ x : TenIdx, (10 * (n : ℤ)) ∣
     (4 * (n : ℤ) * (x.1.val : ℤ) + sgn x) -
     (4 * (n : ℤ) * ((τ x).1.val : ℤ) + sgn (τ x)) - 5 * (n : ℤ) := fun x => by
   have aK : ∀ y : TenIdx, pentTerm (fun j => root (10 * n) (d j : ℤ)) y =
       root (10 * n) (4 * (n : ℤ) * (y.1.val : ℤ) + sgn y) := fun ⟨j, b⟩ => by
     have hr5 : root 5 (2 * (j.val : ℤ)) = root (10 * n) (4 * (n : ℤ) * (j.val : ℤ)) := by
       rw [show 10 * n = (2 * n) * 5 by ring1,
         show 4 * (n : ℤ) * (j.val : ℤ) = ↑(2 * n) * (2 * (j.val : ℤ)) by push_cast; ring1]
       exact (rml (by omega : 2 * n ≠ 0) 5 _).symm
     cases b <;> simp [pentTerm, sgn, hr5, ← r_ng, ← r_ad]
   have hs := aA x; rw [aK, aK] at hs
   have heq : root (10 * n) (4 * (n : ℤ) * (x.1.val : ℤ) + sgn x) =
       root (10 * n) (4 * (n : ℤ) * ((τ x).1.val : ℤ) + sgn (τ x) + 5 * (n : ℤ)) := by
     rw [show 10 * n = 2 * (5 * n) by ring1, show (5 : ℤ) * n = (5 * n : ℕ) by push_cast; ring1,
       r_ah (by omega : 0 < 5 * n), show 2 * (5 * n) = 10 * n by ring1]
     linear_combination hs
   rcases (rt_e hN _ _).mp heq with ⟨q, hq⟩; exact ⟨q, by push_cast at hq; linarith⟩
 have kX : n % 2 = 0 := by
   rcases mA (0, true) with ⟨q, hq⟩
   have h2 : sgn (τ (0, true)) % 2 = (d 0 : ℤ) % 2 := by
     have := (hd (τ (0, true)).1).2.2; dsimp only [sgn]; split_ifs <;> omega
   simp only [sgn, ↓reduceIte, val_zero, cast_eq_zero, mul_zero, zero_add] at hq
   have : 5 * (n : ℤ) = (d 0 : ℤ) - sgn (τ (0, true)) -
       2 * (2 * (n : ℤ) * ((τ (0, true)).1.val : ℤ) + 5 * (n : ℤ) * q) := by linarith
   omega
 set m : ℕ := n / 2; have hnm : n = 2 * m := by omega
 have hm : 1 ≤ m := by omega
 let ρ : TenIdx → TenIdx := fun x => flip (τ x)
 have hρ_inj : Injective ρ := fl_b.1.comp (Involutive.bijective aI).1
 have hρ : ∀ x : TenIdx, (20 * (m : ℤ)) ∣
     sgn x + sgn (ρ x) - (10 * (m : ℤ) + 8 * (m : ℤ) * (((ρ x).1.val : ℤ) - (x.1.val : ℤ))) :=
   fun x => by
     rcases mA x with ⟨q, hq⟩
     refine ⟨q, ?_⟩
     rw [show sgn (ρ x) = -sgn (τ x) from mW (τ x), show (ρ x).1 = (τ x).1 from rfl]
     rw [show (n : ℤ) = 2 * m by omega] at hq; linarith
 have hρ_alt : ∀ (u : TenIdx) (k : ℕ), ∃ o : ℤ, o % 2 = (k : ℤ) % 2 ∧
     sgn u - (-1 : ℤ) ^ k * sgn (ρ^[k] u) = 2 * (m : ℤ) * o := fun u k => by
   induction k with
   | zero => exact ⟨0, rfl, by simp⟩
   | succ k ih =>
     rcases ih with ⟨o, ho, h1⟩; rcases hρ (ρ^[k] u) with ⟨q, hq⟩
     set v := ρ^[k] u
     refine ⟨o + (-1 : ℤ) ^ k * (5 + 4 * (((ρ v).1.val : ℤ) - v.1.val) + 10 * q), ?_, ?_⟩
     · rcases Nat.even_or_odd k with hk|hk
       · rw [hk.neg_one_pow]; omega
       · rw [hk.neg_one_pow]; omega
     · rw [iterate_succ_apply', pow_succ']; change sgn u - (-1) * (-1) ^ k * sgn (ρ v) = _
       have hs : sgn v + sgn (ρ v) = 2 * m * (5 + 4 * (((ρ v).1.val : ℤ) - v.1.val) + 10 * q) :=
         by linarith
       linear_combination h1 + (-1 : ℤ) ^ k * hs
 have hρ_not_flip : ∀ (k : ℕ) (u : TenIdx), ρ^[k] u ≠ flip u := by
   intro k; induction k using Nat.strong_induction_on with
   | h k ih =>
     intro u heq
     rcases k with _|_|k
     · exact zC u heq.symm
     · rcases hρ_alt u 1 with ⟨o, ho, h1⟩
       rw [heq, mW] at h1
       have : o = 0 := mul_right_cancel₀ (show (m : ℤ) ≠ 0 by omega) (by linarith)
       omega
     · by_cases aD : k % 2 = 1
       · rcases hρ_alt u (k + 2) with ⟨o, ho, h1⟩
         have nI : (-1 : ℤ) ^ (k + 2) = -1 := Odd.neg_one_pow ⟨k / 2 + 1, by omega⟩
         rw [heq, mW, nI] at h1
         have : o = 0 := mul_right_cancel₀ (show (m : ℤ) ≠ 0 by omega) (by linarith)
         omega
       · have BB : ρ (ρ^[k + 1] u) = flip u := by rwa [← iterate_succ_apply' ρ (k + 1) u]
         have gI : ρ u = flip (ρ^[k + 1] u) := by
           dsimp only [ρ] at BB ⊢; rw [← aI (ρ^[k + 1] u), fl_b.1 BB]
         have : ρ^[k] (ρ u) = flip (ρ u) := by
           rw [← Function.iterate_succ_apply, gI, fl_i]
         exact ih k (by omega) (ρ u) this
 have aU : ∀ (u : TenIdx) {i j : ℕ}, (ρ^[i] u).1 = (ρ^[j] u).1 → ρ^[i] u = ρ^[j] u := by
   intro u i j hij
   have cO : ∀ a b : TenIdx, a.1 = b.1 → a = b ∨ a = flip b := fun ⟨ja, ba⟩ ⟨jb, bb⟩ h => by
     dsimp at h; subst h; cases ba <;> cases bb <;> simp [flip]
   rcases cO _ _ hij with h|h
   · exact h
   · exfalso
     by_cases hle : j ≤ i
     · rw [show i = (i - j) + j by omega, iterate_add_apply] at h
       exact hρ_not_flip (i - j) (ρ^[j] u) h
     · have h' : ρ^[j - i] (ρ^[i] u) = flip (ρ^[i] u) := by
         rw [← iterate_add_apply, show j - i + i = j by omega,
           ← fl_i (ρ^[j] u), ← h]
       exact hρ_not_flip (j - i) (ρ^[i] u) h'
 have hcyc : ∀ u : TenIdx, ∃ L, (L = 1 ∨ L = 3 ∨ L = 4 ∨ L = 5) ∧ ρ^[L] u = u := fun u => by
   obtain ⟨i, j, hij, jA⟩ : ∃ i j : Fin 6, i < j ∧ (ρ^[i.val] u).1 = (ρ^[j.val] u).1 := by
     by_contra aG; simp only [not_exists, not_and] at aG
     have bD : Injective (fun i : Fin 6 => (ρ^[i.val] u).1) := fun i j h => by
       rcases lt_trichotomy i j with hlt|heq|hgt
       · exact (aG i j hlt h).elim
       · exact heq
       · exact (aG j i hgt h.symm).elim
     have := Fintype.card_le_of_injective _ bD; norm_num at this
   have hit : ρ^[j.val - i.val] u = u := hρ_inj.iterate i.val (by
       rw [← iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact (aU u jA).symm)
   set L := j.val - i.val; have hL : 1 ≤ L ∧ L ≤ 5 := ⟨by omega, by omega⟩
   by_cases h2 : L = 2
   · rw [h2] at hit
     refine ⟨1, Or.inl rfl, ?_⟩
     rcases hρ u with ⟨q₁, hq₁⟩; rcases hρ (ρ u) with ⟨q₂, hq₂⟩
     have h2u : ρ (ρ u) = u := hit; rw [h2u] at hq₂
     have he0 : 16 * (((ρ u).1.val : ℤ) - u.1.val) + 20 * (q₁ - q₂) = 0 :=
       (mul_eq_zero.mp (show (m : ℤ) * _ =
         0 by linarith)).resolve_left (by exact_mod_cast (show m ≠ 0 by omega))
     have := u.1.isLt; have := (ρ u).1.isLt
     exact aU u (i := 1) (j := 0) (Fin.ext (by dsimp; omega))
   · exact ⟨L, by omega, hit⟩
 by_cases h4 : ∃ u : TenIdx, ρ^[4] u = u ∧ ρ u ≠ u
 · right; refine ⟨kX, ?_⟩
   obtain ⟨u, hu4, hu1⟩ := h4
   have mB : ∀ i j : Fin 4, i ≠ j → (ρ^[i.val] u).1 ≠ (ρ^[j.val] u).1 := fun i j hij h => by
     wlog hlt : i < j generalizing i j
     · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
     have hit : ρ^[j.val - i.val] u = u := hρ_inj.iterate i.val (by
       rw [← iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact (aU u h).symm)
     have : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 := by omega
     rcases this with e|e|e
     · exact hu1 (by rwa [e] at hit)
     · rw [e] at hit; rcases hρ u with ⟨q₁, hq₁⟩; rcases hρ (ρ u) with ⟨q₂, hq₂⟩
       have h2u : ρ (ρ u) = u := hit; rw [h2u] at hq₂
       have := (mul_eq_zero.mp (show (m : ℤ) * (16 * (((ρ u).1.val : ℤ) - u.1.val) +
         20 * (q₁ - q₂)) = 0 by linarith)).resolve_left (cast_ne_zero.mpr (by omega))
       have := u.1.isLt; have := (ρ u).1.isLt
       exact hu1 (aU u (i := 1) (j := 0) (Fin.ext (by dsimp; omega)))
     · rw [e] at hit; exact hu1 (by have : ρ (ρ^[3] u) = u := hu4; rwa [hit] at this)
   set S4 : Finset (Fin 5) := univ.image (fun i : Fin 4 => (ρ^[i.val] u).1)
   have hS4c : S4.card = 4 := by
     rw [card_image_of_injective _ (fun i j h => by_contra fun hij => mB i j hij h)]; simp
   obtain ⟨j0, hj₀S⟩ : ∃ j0 : Fin 5, univ \ S4 = {j0} := card_eq_one.mp (by
     rw [card_sdiff_of_subset (subset_univ _), hS4c]; simp)
   have cN : ∀ j : Fin 5, j ∈ S4 ↔ j ≠ j0 := fun j => by
     have : j ∈ univ \ S4 ↔ j = j0 := by rw [hj₀S, mem_singleton]
     simp only [mem_sdiff, mem_univ, true_and] at this; tauto
   have eB : d j0 = 5 * m := by
     have hr0 : (ρ (j0, true)).1 = j0 := by
       by_contra gS
       obtain ⟨i, _, hi⟩ := mem_image.mp ((cN _).mpr gS)
       let ip : Fin 4 := ⟨(i.val + 3) % 4, by omega⟩
       have hip : ρ (ρ^[ip.val] u) = ρ^[i.val] u := by
         rw [← iterate_succ_apply' ρ ip.val u]; change ρ^[ip.val + 1] u = _
         have hipv : ip.val + 1 = i.val ∨ ip.val + 1 = 4 ∧ i.val = 0 :=
           by dsimp [ip]; fin_cases i <;> simp
         rcases hipv with h|⟨h, h0⟩
         · rw [h]
         · rw [h, h0, hu4]; rfl
       rcases (show ρ (j0, true) = ρ^[i.val] u ∨ ρ (j0, true) = flip (ρ^[i.val] u) by
         rcases hr : ρ (j0, true) with ⟨ja, ba⟩; rcases hb : ρ^[i.val] u with ⟨jb, bb⟩
         rw [hr, hb] at hi; dsimp at hi; subst hi
         cases ba <;> cases bb <;> simp [flip]) with h|h
       · have := congr_arg Prod.fst (hρ_inj (h.trans hip.symm))
         exact ((cN j0).mp (by dsimp at this; rw [this]; exact mem_image_of_mem _ (mem_univ ip)))
           rfl
       · have h1 : τ (j0, true) = ρ^[i.val] u := fl_b.1 h
         have gI : (ρ (ρ^[i.val] u)).1 = j0 := by
           have : ρ (ρ^[i.val] u) = flip (j0, true) := by simp only [ρ, ← h1, aI]
           rw [this]; rfl
         let inx : Fin 4 := ⟨(i.val + 1) % 4, mod_lt _ (by norm_num)⟩
         have hin : ρ^[inx.val] u = ρ (ρ^[i.val] u) := by
           rw [← iterate_succ_apply' ρ i.val u]; dsimp only [inx]
           by_cases h3 : i.val < 3
           · rw [mod_eq_of_lt (by omega)]
           · rw [show i.val = 3 by have := i.isLt; omega]; simpa using hu4.symm
         exact ((cN j0).not.mpr (not_not.mpr rfl))
           (by rw [← gI, ← hin]; exact mem_image_of_mem _ (mem_univ inx))
     have h1 : ρ (j0, true) = (j0, true) := aU (j0, true) (i := 1) (j := 0) hr0
     have hdv := hρ (j0, true); rw [h1] at hdv; dsimp [sgn] at hdv
     have h1' : 1 ≤ (d j0 : ℤ) ∧ (d j0 : ℤ) < 10 * m := ⟨by exact_mod_cast (hd j0).1,
                                                             by have := (hd j0).2.1; omega⟩
     have := Int.eq_zero_of_abs_lt_dvd hdv (abs_lt.mpr ⟨by omega, by omega⟩); omega
   obtain ⟨i0, _, hi0⟩ := mem_image.mp ((cN (j0 + 1)).mpr
     (fun h => absurd (show (1 : Fin 5) = 0 by simpa using congr_arg (· - j0) h) (by omega)))
   set w := ρ^[i0.val] u; have hw4 : ρ^[4] w = w := by
     dsimp only [w]; rw [← iterate_add_apply, add_comm, iterate_add_apply, hu4]
   have gU : ∀ c : Fin 4, ρ^[c.val] w = ρ^[(c.val + i0.val) % 4] u := fun c => by
     dsimp only [w]; rw [← iterate_add_apply]; set k := (c.val + i0.val) % 4
     rcases (by omega : c.val + i0.val = k ∨ c.val + i0.val = k + 4) with hc|hc
     · rw [hc]
     · rw [hc, iterate_add_apply, hu4]
   have hw_in : ∀ r : Fin 4, (ρ^[r.val] w).1 ≠ j0 := fun r => by
     rw [gU r]; exact (cN _).mp (mem_image_of_mem
       (fun i : Fin 4 => (ρ^[i.val] u).1) (mem_univ ⟨_, mod_lt _ (by omega)⟩))
   have jX : ∀ a b : Fin 4, a ≠ b → (ρ^[a.val] w).1 ≠ (ρ^[b.val] w).1 := fun a b hab h => by
     rw [gU a, gU b] at h
     exact mB ⟨_, by omega⟩ ⟨_,
       by omega⟩ (fun he => hab (Fin.ext (by have := Fin.mk.inj he; omega))) h
   let b : Fin 4 → Fin 5 := fun r => (ρ^[r.val] w).1 - j0
   have hb0 : b 0 = 1 := by simp [b, w, hi0]
   have eS : ∀ r, b r ≠ 0 := fun r h => hw_in r (sub_eq_zero.mp h)
   have bV : Injective b := fun x y h => by_contra fun hxy => jX x y hxy (sub_left_inj.mp h)
   rcases hρ w with ⟨q₀, hq₀⟩; rcases hρ (ρ w) with ⟨q₁, hq₁⟩
   rcases hρ (ρ^[2] w) with ⟨q₂, hq₂⟩; rcases hρ (ρ^[3] w) with ⟨q₃, hq₃⟩
   have h3w : ρ (ρ^[3] w) = w := hw4; have h2w : ρ (ρ^[2] w) = ρ^[3] w := rfl
   have h1w : ρ (ρ w) = ρ^[2] w := rfl; rw [h1w] at hq₁; rw [h2w] at hq₂; rw [h3w] at hq₃
   have hbal5 : b 0 + b 2 = b 1 + b 3 := by
     have : (m : ℤ) * (16 * (((ρ w).1.val : ℤ) + (ρ^[3] w).1.val - w.1.val - (ρ^[2] w).1.val) +
         20 * (q₀ - q₁ + q₂ - q₃)) = 0 := by linarith
     have hd5 := (mul_eq_zero.mp this).resolve_left (by positivity)
     have aB : ∀ r : Fin 4, (5 : ℤ) ∣ ((b r).val : ℤ) - (((ρ^[r.val] w).1.val : ℤ) - j0.val) :=
       fun r => by dsimp [b]; rw [val_sub]; have := (ρ^[r.val] w).1.isLt; have := j0.isLt; omega
     rcases aB 0 with ⟨k0, hk₀⟩; rcases aB 1 with ⟨k₁, hk1⟩
     rcases aB 2 with ⟨k₂, hk₂⟩; rcases aB 3 with ⟨k3, hk3⟩
     have h0e : ((b 0).val : ℤ) - ((w.1.val : ℤ) - j0.val) = 5 * k0 := hk₀
     have h1e : ((b 1).val : ℤ) - (((ρ w).1.val : ℤ) - j0.val) = 5 * k₁ := hk1
     have h2e : ((b 2).val : ℤ) - (((ρ^[2] w).1.val : ℤ) - j0.val) = 5 * k₂ := hk₂
     have h3e : ((b 3).val : ℤ) - (((ρ^[3] w).1.val : ℤ) - j0.val) = 5 * k3 := hk3
     exact Fin.ext (by simp only [val_add]; omega)
   have hb2 := zF bV hb0 eS hbal5
   have aR : ∀ (x : TenIdx) (e : ℤ), (20 * (m : ℤ)) ∣ sgn x - e → d x.1 = fdE m e := by
     rintro ⟨j, bx⟩ e ⟨q, hq⟩; dsimp only [fdE]
     rw [show e = sgn (j, bx) + (-q) * (20 * (m : ℤ)) by linarith, add_mul_emod_self_right]
     have h1 := (hd j).1; have h2 := (hd j).2.1
     have hdz : 1 ≤ (d j : ℤ) ∧ (d j : ℤ) < 10 * m := ⟨by exact_mod_cast h1, by omega⟩
     cases bx <;> dsimp only [sgn, ↓reduceIte, false_eq_true]
     · have hmd : (-(d j : ℤ)) % (20 * m) = 20 * m - d j := by
         rw [show -(d j : ℤ) = (20 * (m : ℤ) - d j) + (-1) * (20 * m) by ring1,
           add_mul_emod_self_right, emod_eq_of_lt (by omega) (by omega)]
       simp only [false_eq_true, ↓reduceIte]; rw [hmd]; split_ifs <;> omega
     · have hmd : (d j : ℤ) % (20 * m) = d j := emod_eq_of_lt (by omega) (by omega)
       simp only [↓reduceIte]; rw [hmd]; split_ifs <;> omega
   have bT : ∀ r : Fin 4, ∀ a₁ a₂ : ℕ, (b r).val = a₁ → ((ρ^[r.val + 1] w).1 - j0).val = a₂ →
       (20 * (m : ℤ)) ∣ 8 * (m : ℤ) * (((ρ^[r.val + 1] w).1.val : ℤ) - (ρ^[r.val] w).1.val) -
         8 * (m : ℤ) * ((a₂ : ℤ) - a₁) := fun r a₁ a₂ h1 h2 => by
     have : (5 : ℤ) ∣ (((ρ^[r.val + 1] w).1.val : ℤ) - (ρ^[r.val] w).1.val) - ((a₂ : ℤ) - a₁) := by
       have hvs : ∀ x : Fin 5, ∃ k : ℤ,
         ((x - j0).val : ℤ) = (x.val : ℤ) - j0.val + 5 * k := fun x => by
         by_cases h : j0.val ≤ x.val
         · refine ⟨0, ?_⟩; have : (x - j0).val = x.val - j0.val := by
             have := x.isLt; have := j0.isLt; rw [val_sub]; omega
           omega
         · refine ⟨1, ?_⟩; have : (x - j0).val = x.val + 5 - j0.val := by
             have := x.isLt; have := j0.isLt; rw [val_sub]; omega
           omega
       obtain ⟨c1, hc1⟩ := hvs (ρ^[r.val] w).1; obtain ⟨c2, hc2⟩ := hvs (ρ^[r.val + 1] w).1
       exact ⟨c1 - c2, by dsimp [b] at h1; rw [h1] at hc1; rw [h2] at hc2; linarith⟩
     rcases this with ⟨t, ht⟩; exact ⟨2 * t, by linear_combination 8 * (m : ℤ) * ht⟩
   have b9 : ∀ (r : Fin 4) (c : Fin 5), b r = c → (ρ^[r.val] w).1 = j0 + c := fun r c hc => by
     dsimp [b] at hc; rw [← hc, add_sub_cancel]
   have bE : ∃ s0 : ℤ, d = shiftTuple (-j0) (diamTuple m s0) := by
     rcases hb2 with ⟨hb24, ⟨hb12, hb33⟩|⟨hb13, hb32⟩⟩
     · refine ⟨sgn w + 5 * m, funext fun j => ?_⟩
       dsimp only [shiftTuple]; rw [dm_e]
       have d0 := bT 0 1 2 (congr_arg Fin.val hb0) (congr_arg Fin.val hb12)
       have d1 := bT 1 2 4 (congr_arg Fin.val hb12) (congr_arg Fin.val hb24)
       have d2 := bT 2 4 3 (congr_arg Fin.val hb24) (congr_arg Fin.val hb33)
       rcases d0 with ⟨t0, ht0⟩; rcases d1 with ⟨t₁, ht₁⟩; rcases d2 with ⟨t₂, ht₂⟩
       simp only [val_zero, val_one, val_two, zero_add, iterate_zero, id,
         iterate_one] at ht0 ht₁ ht₂; push_cast at ht0 ht₁ ht₂
       have e1 := aR w (-5 * m + (sgn w + 5 * m)) ⟨0, by ring1⟩
       have e2 := aR (ρ w) (3 * m - (sgn w + 5 * m)) ⟨q₀ + t0 + 1, by linear_combination hq₀ + ht0⟩
       have e4 := aR (ρ^[2] w) (3 * m + (sgn w + 5 * m)) ⟨q₁ + t₁ - q₀ - t0,
         by linear_combination hq₁ + ht₁ - hq₀ - ht0⟩
       have e3 := aR (ρ^[3] w) (-(m : ℤ) - (sgn w + 5 * m))
         ⟨q₂ + t₂ - q₁ - t₁ + q₀ + t0, by linear_combination hq₂ + ht₂ - hq₁ - ht₁ + hq₀ + ht0⟩
       rw [show w.1 = j0 + 1 from b9 0 1 hb0] at e1
       rw [show (ρ w).1 = j0 + 2 from b9 1 2 hb12] at e2
       rw [show (ρ^[2] w).1 = j0 + 4 from b9 2 4 hb24] at e4
       rw [show (ρ^[3] w).1 = j0 + 3 from b9 3 3 hb33] at e3
       rw [show j = j0 + (j - j0) by abel, show j0 + (j - j0) + -j0 = j - j0 by abel]
       generalize j - j0 = i
       rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
         rfl|rfl|rfl|rfl|rfl
       · simp [eB, dRw, fdE, show (5 * (m : ℤ)) % (20 * m) = 5 * m from
           emod_eq_of_lt (by omega) (by omega), show 5 * (m : ℤ) ≤ 10 * m by omega]; omega
       · exact e1
       · exact e2
       · exact e3
       · exact e4
     · refine ⟨5 * m - sgn w, funext fun j => ?_⟩
       dsimp only [shiftTuple]; rw [dm_e]
       have d0 := bT 0 1 3 (congr_arg Fin.val hb0) (congr_arg Fin.val hb13)
       have d1 := bT 1 3 4 (congr_arg Fin.val hb13) (congr_arg Fin.val hb24)
       have d2 := bT 2 4 2 (congr_arg Fin.val hb24) (congr_arg Fin.val hb32)
       rcases d0 with ⟨t0, ht0⟩; rcases d1 with ⟨t₁, ht₁⟩; rcases d2 with ⟨t₂, ht₂⟩
       simp only [val_zero, val_one, val_two, zero_add, iterate_zero, id,
         iterate_one] at ht0 ht₁ ht₂; push_cast at ht0 ht₁ ht₂
       have e1 := aR w (-(-5 * m + (5 * m - sgn w))) ⟨0, by ring1⟩
       have e3 := aR (ρ w) (-(-(m : ℤ) - (5 * m - sgn w))) ⟨q₀ + t0 + 1,
         by linear_combination hq₀ + ht0⟩
       have e4 := aR (ρ^[2] w) (-(3 * m + (5 * m - sgn w))) ⟨q₁ + t₁ - q₀ - t0,
         by linear_combination hq₁ + ht₁ - hq₀ - ht0⟩
       have e2 := aR (ρ^[3] w) (-(3 * m - (5 * m - sgn w)))
         ⟨q₂ + t₂ - q₁ - t₁ + q₀ + t0, by linear_combination hq₂ + ht₂ - hq₁ - ht₁ + hq₀ + ht0⟩
       rw [show w.1 = j0 + 1 from b9 0 1 hb0] at e1
       rw [show (ρ w).1 = j0 + 3 from b9 1 3 hb13] at e3
       rw [show (ρ^[2] w).1 = j0 + 4 from b9 2 4 hb24] at e4
       rw [show (ρ^[3] w).1 = j0 + 2 from b9 3 2 hb32] at e2
       rw [show j = j0 + (j - j0) by abel, show j0 + (j - j0) + -j0 = j - j0 by abel]
       generalize j - j0 = i
       rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
         rfl|rfl|rfl|rfl|rfl
       · simp [eB, dRw, fdE, show (5 * (m : ℤ)) % (20 * m) = 5 * m from
           emod_eq_of_lt (by omega) (by omega), show 5 * (m : ℤ) ≤ 10 * m by omega]; omega
       · exact e1.trans (DP hm _)
       · exact e2.trans (DP hm _)
       · exact e3.trans (DP hm _)
       · exact e4.trans (DP hm _)
   obtain ⟨s0, bE⟩ := bE; exact e7 hm hnm hd aE j0 eB s0 bE
 · have aL : ∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
       (root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹) = 0 := by
     rw [show (∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) * (root (10 * n) (d j : ℤ) +
       (root (10 * n) (d j : ℤ))⁻¹)) = ∑ x : TenIdx, pentTerm (fun j => root (10 * n) (d j : ℤ)) x
       by simp [sum_prod_type, pentTerm, mul_add]]
     have h1 := (Equiv.sum_comp (ofBijective τ (Involutive.bijective aI))
       (pentTerm (fun j => root (10 * n) (d j : ℤ)))).symm
     have h2 : (∑ x : TenIdx, (pentTerm (fun j => root (10 * n) (d j : ℤ)) (τ x) +
         pentTerm (fun j => root (10 * n) (d j : ℤ)) x)) = 0 := sum_eq_zero fun x _ => aA x
     simp only [Equiv.ofBijective_apply] at h1; rw [sum_add_distrib, ← h1, ← two_mul] at h2
     exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
   have aG : ∀ j : Fin 5, ∃ c : ℕ,
     (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9) ∧ d j = c * m := fun j => by
     obtain ⟨L, hLodd, hLj⟩ : ∃ L, L % 2 = 1 ∧ ρ^[L] (j, true) = (j, true) := by
       obtain ⟨L, hL, hLj⟩ := hcyc (j, true); rcases hL with rfl|rfl|rfl|rfl
       · exact ⟨1, rfl, hLj⟩
       · exact ⟨3, rfl, hLj⟩
       · exact ⟨1, rfl, by_contra fun h1 => not_exists.mp h4 (j, true) ⟨hLj, h1⟩⟩
       · exact ⟨5, rfl, hLj⟩
     rcases hρ_alt (j, true) L with ⟨o, ho, hoL⟩
     rw [hLj, Odd.neg_one_pow ⟨L / 2, by omega⟩] at hoL
     have hdj : (d j : ℤ) = o * m := by dsimp [sgn] at hoL; linarith
     have := (hd j).1; have := (hd j).2.1; have : 1 ≤ d j ∧ d j < 10 * m := by have := hd j; omega
     have : 0 < o ∧ o < 10 := ⟨pos_of_mul_pos_left (show 0 < o * (m : ℤ) by omega) (by positivity),
       lt_of_mul_lt_mul_right (show o * (m : ℤ) < 10 * m by omega) (by positivity)⟩
     exact ⟨o.toNat, by omega, by exact_mod_cast (show (d j : ℤ) = o.toNat * m by
       rw [toNat_of_nonneg (by omega)]; exact hdj)⟩
   rcases oMm hm hnm aL aE aG with ⟨d₀, hd₀, heq⟩ | ⟨m', k, s, hs, hnm', heq⟩
   · exact Or.inl ⟨d₀, mem_Icc.mpr ⟨heq 0 ▸ (hd 0).1, hd₀⟩, funext heq⟩
   · have : m' = m := by omega
     subst this; exact Or.inr ⟨kX, k, s, hs, heq⟩
private lemma m9 {g : Fin 5 → ℕ} (hg : g ∈ spAl) :
   ∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) * (root 60 (g j : ℤ) + (root 60 (g j : ℤ))⁻¹) = 0 := by
 have hr5 : ∀ j : Fin 5, root 5 (2 * (j.val : ℤ)) = root 60 (24 * (j.val : ℤ)) := fun j => by
   have h := (rml (by norm_num : (12 : ℕ) ≠ 0) 5 (2 * (j.val : ℤ))).symm
   simpa [← mul_assoc] using h
 have hr : ∀ k : ℤ, root 60 k = root 60 (k % 60) := fun k =>
   (rt_e (by norm_num) _ _).mpr ⟨k / 60, by push_cast; linarith [emod_add_mul_ediv k 60]⟩
 have hopp0 : ∀ a : ℤ, root 60 (a + 30) = -root 60 a := fun a => r_ah (by norm_num : 0 < 30) a
 have aA : ∀ a : ℤ, root 60 a + root 60 (a + 30) = 0 := fun a => by
   rw [hopp0 a]; ring1
 have h3 : ∀ a : ℤ, root 60 a + root 60 (a + 20) + root 60 (a + 40) = 0 := fun a => by
   have h1 : root 60 20 = root 3 1 := by simpa using rml (by norm_num : (20 : ℕ) ≠ 0) 3 1
   have h2 : root 60 40 = root 3 2 := by simpa using rml (by norm_num : (20 : ℕ) ≠ 0) 3 2
   have h3s : 1 + root 3 1 + root 3 2 = 0 := by
     have hm : (root 3 1 - 1) * (1 + root 3 1 + root 3 2) = 0 := by
       rw [show root 3 2 = (root 3 1) ^ 2 by rw [r_pw]; norm_num]
       calc (root 3 1 - 1) * (1 + root 3 1 + root 3 1 ^ 2) = root 3 1 ^ 3 - 1 := by ring1
         _ = 0 := by rw [r_ps (by norm_num), sub_self]
     refine (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr fun h => ?_)
     rcases (rt1 (by norm_num) 1).mp h with ⟨q, hq⟩; omega
   rw [r_ad, r_ad, h1, h2]; linear_combination root 60 a * h3s
 have h5s : root 60 10 + root 60 12 + root 60 24 + root 60 36 + root 60 48 + root 60 50 = 0 := by
   have aM := j8 1 (by omega); rw [sum_univ_five] at aM
   have hm : ∀ t : ℤ, root 5 t = root 60 (12 * t) := fun t =>
     (rml (by norm_num : (12 : ℕ) ≠ 0) 5 t).symm
   simp only [one_mul, hm, val_zero, val_one, val_two, show (3 : Fin 5).val = 3 from rfl,
     show (4 : Fin 5).val = 4 from rfl,
     Nat.cast_zero, cast_one, cast_ofNat] at aM
   change root 60 0 + root 60 12 + root 60 24 + root 60 36 + root 60 48 = 0 at aM
   have h6 : root 60 10 + root 60 50 - root 60 0 = 0 := by
     have h30 := h3 30
     rw [show (30 : ℤ) + 20 = 50 by norm_num, show (30 : ℤ) + 40 = 70 by norm_num,
       show root 60 70 = root 60 10 from
         (rt_e (by norm_num) _ _).mpr ⟨1, by norm_num⟩] at h30
     have h0 := aA 0; rw [zero_add] at h0; linear_combination h30 - h0
   linear_combination aM + h6
 have ha6 : ∀ e : ℤ, root 60 (e + 10) + root 60 (e + 12) + root 60 (e + 24) +
     root 60 (e + 36) + root 60 (e + 48) + root 60 (e + 50) = 0 := fun e => by
   simp only [r_ad]; linear_combination root 60 e * h5s
 simp_rw [sum_univ_five, hr5, ← r_ng, mul_add, ← r_ad]
 simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil, or_false] at hg
 rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals
   simp only [val_zero, val_one, val_two, cons_val_zero, cons_val_one,
     Matrix.cons_val, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
   norm_num; rw [show ∀ (a₁ a₂ a₃ a₄ a5 a6 a7 a8 a9 a₁₀ : ℤ),
     root 60 a₁ + root 60 a₂ + (root 60 a₃ + root 60 a₄) + (root 60 a5 + root 60 a6) +
       (root 60 a7 + root 60 a8) + (root 60 a9 + root 60 a₁₀) =
     root 60 (a₁ % 60) + root 60 (a₂ % 60) + (root 60 (a₃ % 60) + root 60 (a₄ % 60)) +
       (root 60 (a5 % 60) + root 60 (a6 % 60)) + (root 60 (a7 % 60) + root 60 (a8 % 60)) +
       (root 60 (a9 % 60) + root 60 (a₁₀ % 60)) from fun a₁ a₂ a₃ a₄ a5 a6 a7 a8 a9 a₁₀ => by
     rw [← hr a₁, ← hr a₂, ← hr a₃, ← hr a₄, ← hr a5, ← hr a6, ← hr a7, ← hr a8, ← hr a9,
       ← hr a₁₀]]
   norm_num
 · have a := aA 4; have b := aA 26; norm_num at a b; linear_combination h5s + a + b
 · have h := ha6 42; norm_num at h; rw [hr 66, hr 78, hr 90, hr 92] at h
   have a := aA 4; have b := aA 20; norm_num at h a b; linear_combination h + a + b
 · have c := h3 6; have d := h3 18; have a := aA 0; have b :=
     aA 24; norm_num at a b c d; linear_combination c + d + a + b
 · have c := h3 8; have d := h3 12; have a := aA 6; have b :=
     aA 24; norm_num at a b c d; linear_combination c + d + a + b
 · have c := h3 9; have d := h3 11; have a := aA 7; have b :=
     aA 23; norm_num at a b c d; linear_combination c + d + a + b
 · have h := ha6 42; norm_num at h; rw [hr 66, hr 78, hr 90, hr 92] at h
   have a := aA 3; have b := aA 21; norm_num at h a b; linear_combination h + a + b
 · have a := aA 3; have b := aA 27; norm_num at a b; linear_combination h5s + a + b
 · have c := h3 6; have d := h3 14; have a := aA 3; have b :=
     aA 27; norm_num at a b c d; linear_combination c + d + a + b
 · have c := h3 10; have d := h3 14; have a := aA 3; have b :=
     aA 21; norm_num at a b c d; linear_combination c + d + a + b
 · have h := ha6 12; norm_num at h; rw [hr 60, hr 62] at h
   have a := aA 26; have b := aA 28; norm_num at h a b; linear_combination h + a + b
 · have h := ha6 30; norm_num at h; rw [hr 66, hr 78, hr 80] at h
   have a := aA 2; have b := aA 28; norm_num at h a b; linear_combination h + a + b
 · have c := h3 1; have d := h3 3; have a := aA 25; have b :=
     aA 29; norm_num at a b c d; linear_combination c + d + a + b
 · have c := h3 5; have d := h3 19; have a := aA 1; have b :=
     aA 23; norm_num at a b c d; linear_combination c + d + a + b
 · have c := h3 3; have d := h3 17; have a := aA 1; have b :=
     aA 29; norm_num at a b c d; linear_combination c + d + a + b
private lemma k7 {N : ℕ} (hN : 0 < N) (k : ℤ) :
   (root N k).re = cos (2 * rp * (k : ℝ) / (N : ℝ)) ∧
   (root N k).im = sin (2 * rp * (k : ℝ) / (N : ℝ)) := by
 have _ := hN; dsimp only [root]; have : 2 * ↑rp * I * (k : ℂ) / (N : ℂ) =
     ((2 * rp * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * I := by push_cast; ring1
 rw [this]; exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
private lemma sporadic_cos_pos {g : Fin 5 → ℕ} (hg : g ∈ spAl) :
   0 < ∑ j : Fin 5, cos (rp * (g j : ℝ) / 30) := by
 let c : ℕ → ℝ := fun k => cos (rp * (k : ℝ) / 30)
 let s : ℕ → ℝ := fun k => sin (rp * (k : ℝ) / 30)
 set φ : ℝ := (1 + sqrt 5) / 2; obtain ⟨hc6, d5, _, _⟩ := g5
 have hs5 : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
 have hs5p : 0 < sqrt 5 := sqrt_pos.mpr (by norm_num)
 have hs5b : (2 : ℝ) < sqrt 5 ∧ sqrt 5 < 5 / 2 :=
   ⟨(sq_lt_sq₀ (by norm_num) hs5p.le).mp (by rw [hs5]; norm_num),
    (sq_lt_sq₀ hs5p.le (by norm_num)).mp (by rw [hs5]; norm_num)⟩
 have hφ2 : φ ^ 2 = φ + 1 := by dsimp [φ]; linear_combination hs5 / 4
 have hφ3 : φ ^ 2 * ((φ - 1) / 2) = φ / 2 := by linear_combination φ / 2 * hφ2
 have hc6' : c 6 = φ / 2 := by
   dsimp [c, φ]; rw [show rp * 6 / 30 = rp / 5 by ring1, hc6]
 have d5' : c 12 = (φ - 1) / 2 := by
   dsimp [c, φ]; rw [show rp * 12 / 30 = 2 * rp / 5 by ring1, d5]
 have kO : c 10 = 1 / 2 := by
   dsimp [c]; rw [show rp * 10 / 30 = rp / 3 by ring1, Real.cos_pi_div_three]
 have bG : c 15 = 0 := by
   dsimp [c]; rw [show rp * 15 / 30 = rp / 2 by ring1, cos_pi_div_two]
 have aO : ∀ k ≤ 30, c (30 - k) = -c k := fun k hk => by
   dsimp [c]; rw [Nat.cast_sub hk, show rp * (((30:ℕ):ℝ) - k) / 30 =
     rp - rp * (k:ℝ) / 30 by push_cast; ring1, cos_pi_sub]
 have cA : ∀ k ≤ 15, c (15 - k) = s k := fun k hk => by
   dsimp [c, s]; rw [Nat.cast_sub hk, show rp * (((15:ℕ):ℝ) - k) / 30 =
     rp / 2 - rp * (k:ℝ) / 30 by push_cast; ring1, Real.cos_pi_div_two_sub]
 have aH : ∀ k < 15, 0 < c k := fun k hk => cos_pos_of_mem_Ioo (by
   have : rp * (k : ℝ) < rp * 15 := mul_lt_mul_of_pos_left (by exact_mod_cast hk) pi_pos
   exact ⟨by linarith [pi_pos, show (0 : ℝ) ≤ rp * k / 30 by positivity], by linarith⟩)
 have eC : ∀ a b, a < b → b ≤ 30 → c b < c a := fun a b hab hb => by
   have h1 := mul_lt_mul_of_pos_left (show (a : ℝ) < b by exact_mod_cast hab) pi_pos
   have h2 := mul_le_mul_of_nonneg_left (show (b : ℝ) ≤ 30 by exact_mod_cast hb) pi_pos.le
   exact strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
 have gB : ∀ k : Fin 5, g (k + 1) = g (k + 4) → g (k + 2) = g (k + 3) →
     (∑ j : Fin 5,
       c (g j)) = (3 - φ) * (φ ^ 2 * c (g (k + 1)) + c (g (k + 2))) := fun k e1 e2 => by
   have aP : (∑ m : Fin 5, root 5 (2 * (m.val : ℤ)) * ((2 * c (g (k + m)) : ℝ) : ℂ)) = 0 := by
     have hsk := (Equiv.sum_comp (addLeft k) fun j => root 5 (2 * (j.val : ℤ)) *
       (root 60 (g j : ℤ) + (root 60 (g j : ℤ))⁻¹)).trans (m9 hg)
     rw [← mul_zero (root 5 (-2 * (k.val : ℤ))), ← hsk, mul_sum]
     symm; refine sum_congr rfl fun m _ => ?_
     have hrm : root 5 (-2 * (k.val : ℤ)) * root 5 (2 * ((k + m).val : ℤ)) = root 5 (2 *
       (m.val : ℤ)) := by
       rw [← r_ad, rt_e (by norm_num), val_add]
       exact ⟨-2 * ((k.val + m.val) / 5 : ℕ),
         by push_cast; linarith [mod_add_div (k.val + m.val) 5]⟩
     have hrc : root 60 (g (k + m) : ℤ) + (root 60 (g (k + m) : ℤ))⁻¹ = ((2 * c (g (k +
       m)) : ℝ) : ℂ) := by
       rw [show (60 : ℕ) = 10 * 6 from rfl, j9 (by norm_num)]
       dsimp only [c]; congr 3; push_cast; ring1
     dsimp only [Equiv.coe_addLeft]; rw [hrc, ← mul_assoc, hrm]
   have aL : (∑ m : Fin 5, (root 5 (2 * (m.val : ℤ))).re * (2 * c (g (k + m)))) = 0 := by
     simpa [mul_re, ofReal_re, ofReal_im] using congr_arg Complex.re aP
   have hrre : ∀ m : Fin 5, (root 5 (2 * (m.val : ℤ))).re = cos (2 * rp * (2 * (m.val : ℝ)) / 5) :=
     fun m => by simpa [mul_assoc] using (k7 (by norm_num : 0 < 5) (2 * (m.val : ℤ))).1
   simp_rw [hrre] at aL; rw [sum_univ_five] at aL
   simp only [isValue, val_zero, val_one, val_two, show (3:Fin 5).val = 3 from rfl,
     show (4:Fin 5).val = 4 from rfl, add_zero, ← e1, ← e2, Nat.cast_zero, mul_zero, zero_div,
       Real.cos_zero, one_mul] at aL
   have r1 : cos (2 * rp * (2 * ((1:ℕ):ℝ)) / 5) = -φ / 2 := by
     rw [show 2 * rp * (2 * ((1:ℕ):ℝ)) / 5 = rp - rp / 5 by push_cast; ring1,
       cos_pi_sub, hc6]; dsimp [φ]; ring1
   have r2 : cos (2 * rp * (2 * ((2:ℕ):ℝ)) / 5) = (φ - 1) / 2 := by
     rw [show 2 * rp * (2 * ((2:ℕ):ℝ)) / 5 = 2 * rp - 2 * rp / 5 by push_cast; ring1,
       cos_two_pi_sub, d5]
   have r3 : cos (2 * rp * (2 * ((3:ℕ):ℝ)) / 5) = (φ - 1) / 2 := by
     rw [show 2 * rp * (2 * ((3:ℕ):ℝ)) / 5 = 2 * rp / 5 + 2 * rp by push_cast; ring1,
       Real.cos_add_two_pi, d5]
   have r4 : cos (2 * rp * (2 * ((4:ℕ):ℝ)) / 5) = -φ / 2 := by
     rw [show 2 * rp * (2 * ((4:ℕ):ℝ)) / 5 = (rp / 5 + rp) + 2 * rp by push_cast; ring1,
       Real.cos_add_two_pi, Real.cos_add_pi, hc6]; dsimp [φ]; ring1
   push_cast at r1 r2 r3 r4 aL
   have hsc : (∑ j : Fin 5, c (g j)) = c (g k) + 2 * c (g (k + 1)) + 2 * c (g (k + 2)) := by
     rw [← Equiv.sum_comp (addLeft k), sum_univ_five]
     dsimp only [Equiv.coe_addLeft]; simp only [isValue, add_zero, ← e1, ← e2]; ring1
   rw [r1, r2, r3, r4] at aL
   rw [hsc, show c (g k) = φ * c (g (k + 1)) - (φ - 1) * c (g (k +
     2)) by linarith]; linear_combination (φ - 2) * c (g (k + 1)) * hφ2
 have h3p : 0 < 3 - φ := by dsimp [φ]; linarith [hs5b.2]
 change 0 < ∑ j : Fin 5, c (g j)
 have aT : (∀ j, g j ≤ 15) → g 0 < 15 → 0 < ∑ j : Fin 5, c (g j) := fun hle h0 =>
   Finset.sum_pos' (fun j _ => (lt_or_eq_of_le (hle j)).elim (fun h => (aH _ h).le)
     (fun h => by simp [h, bG])) ⟨0, mem_univ _, aH _ h0⟩
 have hs1p : 0 < s 1 := cA 1 (by omega) ▸ aH 14 (by omega); have mX : 2 * s 1 < c 12 := by
   have h3 : c 12 = 3 * s 1 - 4 * s 1 ^ 3 := by
     rw [show (12:ℕ) = 15 - 3 from rfl, cA 3 (by omega)]; dsimp [s]; push_cast
     rw [show rp * 3 / 30 = 3 * (rp * 1 / 30) by ring1,
       Real.sin_three_mul]
   have hlt : s 1 < 1 / 2 := by
     have := eC 10 14 (by omega) (by omega)
     rw [kO, show (14 : ℕ) = 15 - 1 from rfl, cA 1 (by omega)] at this; linarith
   have hsq : s 1 ^ 2 < (1 / 2 : ℝ) ^ 2 := (sq_lt_sq₀ hs1p.le (by norm_num)).mpr hlt
   linarith [mul_pos hs1p (show 0 < 1 - 4 * s 1 ^ 2 by linarith)]
 have dN := hg; simp only [spAl, sIn, sOt, cons_append, nil_append,
   List.mem_cons, not_mem_nil, or_false] at dN
 rcases dN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · rw [gB 0 rfl rfl]; dsimp; rw [d5', show (22:ℕ)=30-8 from rfl, aO 8 (by omega)]
   exact mul_pos h3p (by linarith [hφ3, hc6' ▸ eC 6 8 (by omega) (by omega)])
 · rw [gB 3 rfl rfl]; dsimp; rw [hc6', show (16:ℕ)=30-14 from rfl, aO 14 (by omega),
     show (14:ℕ)=15-1 from rfl, cA 1 (by omega)]
   have hφp : 0 < φ := by dsimp [φ]; linarith [hs5p]
   have : φ ^ 2 * s 1 < φ ^ 2 * ((φ - 1) / 4) :=
     mul_lt_mul_of_pos_left (by linarith [mX, d5']) (sq_pos_of_pos hφp)
   exact mul_pos h3p (by linarith [hφ3, hφp])
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
 · rw [gB 0 rfl rfl]; dsimp; rw [d5', show (20:ℕ)=30-10 from rfl, aO 10 (by omega), kO]
   exact mul_pos h3p (by dsimp [φ] at hφ3 ⊢; linarith [hφ3, hs5b.1])
 · rw [gB 0 rfl rfl]; dsimp; rw [show (13:ℕ)=15-2 from rfl, cA 2 (by omega),
     show (19:ℕ)=30-11 from rfl, aO 11 (by omega), show (11:ℕ)=15-4 from rfl, cA 4 (by omega)]
   have hs4 : s 4 = 2 * s 2 * c 2 := by
     dsimp [s, c]; rw [show rp * 4 / 30 = 2 * (rp * 2 / 30) by ring1, Real.sin_two_mul]
   have hs2p : 0 < s 2 := cA 2 (by omega) ▸ aH 13 (by omega)
   have hc2 : c 2 ≤ 1 := Real.cos_le_one _
   exact mul_pos h3p (by linarith [mul_pos hs2p (show 0 < φ ^ 2 - 2 *
                          c 2 by rw [hφ2]; dsimp [φ]; linarith [hs5b.1])])
 · rw [sum_univ_five]; dsimp; rw [show (20:ℕ)=30-10 from rfl, aO 10 (by omega)]
   linarith [hc6', bG, kO]
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
 · rw [sum_univ_five]; dsimp; rw [show (18:ℕ)=30-12 from rfl, aO 12 (by omega)]
   linarith [kO, bG, eC 10 12 (by omega) (by omega)]
 · rw [sum_univ_five]; dsimp; rw [show (16:ℕ)=30-14 from rfl, aO 14 (by omega)]
   linarith [eC 2 14 (by omega) (by omega), aH 2 (by omega), aH 12 (by omega)]
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
 · rw [gB 3 rfl rfl]; dsimp; rw [show (17:ℕ)=30-13 from rfl, aO 13 (by omega),
     show (13:ℕ)=15-2 from rfl, cA 2 (by omega)]
   have hs2 : s 2 = 2 * s 1 * c 1 := by
     dsimp [s, c]; push_cast; rw [show rp * 2 / 30 = 2 * (rp * 1 / 30) by ring1, Real.sin_two_mul]
   have hs2c : s 2 ≤ 2 * s 1 := by
     rw [hs2]; simpa using mul_le_mul_of_nonneg_left (show c 1 ≤ 1 from Real.cos_le_one _)
       (by linarith)
   have hφp : 0 < φ := by dsimp [φ]; linarith [hs5p]
   have : φ ^ 2 * s 2 < φ ^ 2 * ((φ - 1) / 2) :=
     mul_lt_mul_of_pos_left (by linarith [hs2c, mX, d5']) (sq_pos_of_pos hφp)
   exact mul_pos h3p (by linarith [hφ3, hc6', eC 1 6 (by omega) (by omega)])
 · exact aT (fun j => by fin_cases j <;> norm_num) (by norm_num)
private lemma sporadic_zero_cos_zero {g : Fin 5 → ℕ} (hg : g ∈ sporadicThreeZero) :
   ∑ j : Fin 5, cos (rp * (g j : ℝ) / 30) = 0 := by
 have aO : ∀ a b : ℕ, a + b = 30 →
     cos (rp * (a : ℝ) / 30) + cos (rp * (b : ℝ) / 30) = 0 := fun a b h => by
   have hb : (b : ℝ) = 30 - (a : ℝ) := by
     have : (a : ℝ) + (b : ℝ) = 30 := by exact_mod_cast h
     linarith
   rw [hb, show rp * (30 - (a : ℝ)) / 30 = rp - rp * (a : ℝ) / 30 by ring1,
     cos_pi_sub, add_neg_cancel]
 have h15 : cos (rp * ((15 : ℕ) : ℝ) / 30) = 0 := by
   rw [show rp * ((15 : ℕ) : ℝ) / 30 = rp / 2 by push_cast; ring1, cos_pi_div_two]
 rw [sum_univ_five]; simp only [sporadicThreeZero, List.mem_cons, not_mem_nil, or_false] at hg
 rcases hg with rfl|rfl|rfl|rfl
 · dsimp only [isValue, cons_val_zero, cons_val_one, Matrix.cons_val]
   linear_combination aO 6 24 rfl + aO 10 20 rfl + h15
 · dsimp only [isValue, cons_val_zero, cons_val_one, Matrix.cons_val]
   linear_combination aO 24 6 rfl + aO 20 10 rfl + h15
 · dsimp only [isValue, cons_val_zero, cons_val_one, Matrix.cons_val]
   linear_combination aO 10 20 rfl + aO 12 18 rfl + h15
 · dsimp only [isValue, cons_val_zero, cons_val_one, Matrix.cons_val]
   linear_combination aO 20 10 rfl + aO 18 12 rfl + h15
private lemma m8 (g : Fin 5 → ℕ) :
   g ∈ sporadicAsymPos ∨ g ∈ sporadicThreePos ↔ g ∈ spAl := by
 have heq : ∀ l1 l2 : List (Fin 5 → ℕ), (∀ x ∈ l1, x ∈ l2) → (∀ x ∈ l2, x ∈ l1) →
     (g ∈ l1 ↔ g ∈ l2) := fun _ _ h1 h2 => ⟨h1 g, h2 g⟩
 rw [← List.mem_append]
 refine heq _ _ ?_ ?_ <;> intro x hx <;> dsimp only [sporadicAsymPos, sporadicThreePos, spAl, sIn,
     sOt, cons_append, nil_append] at hx ⊢ <;>
   simp only [List.mem_cons, not_mem_nil, or_false] at hx ⊢ <;>
   rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
private noncomputable def cM (n : ℕ) : Finset (Fin 5 → ℕ) :=
 (Icc 1 ((5 * n - 1) / 2)).image (fun d₀ _ => d₀)
private noncomputable def dSt (n : ℕ) : Finset (Fin 5 → ℕ) :=
 if n % 2 = 0 then
   ((univ : Finset (Fin 5)) ×ˢ dCan (n / 2)).image
     (fun p => shiftTuple p.1 (diamTuple (n / 2) p.2))
 else ∅
private noncomputable def sSt (n : ℕ) : Finset (Fin 5 → ℕ) :=
 if n % 6 = 0 then
   ((univ : Finset (Fin 5)) ×ˢ
     (spAl.toFinset.filter (fun g => ∀ j, ((n / 6) * g j) % 2 = ((n / 6) * g 0) % 2))).image
     (fun p => shiftTuple p.1 (fun j => (n / 6) * p.2 j))
 else ∅
private noncomputable def aSp (n : ℕ) : Finset (Fin 5 → ℕ) :=
 cM n ∪ dSt n ∪ sSt n
private lemma supportTuple_mem_iff {n : ℕ} (hn : 1 ≤ n) (d : Fin 5 → ℕ) :
   IsSupportTuple n d ↔ d ∈ aSp n := by
 have hN : 0 < 10 * n := by omega
 constructor
 · rintro ⟨hd, hsum, aE⟩
   have hzpow : ∀ j : Fin 5, (root (10 * n) (d j : ℤ)) ^ (10 * n) = 1 := fun j => r_ps hN.ne' _
   have hzne : ∀ j : Fin 5, root (10 * n) (d j : ℤ) ≠ 1 ∧ root (10 * n) (d j : ℤ) ≠ -1 := by
     intro j; obtain ⟨hd1, hd2, _⟩ := hd j; have hd2' : 2 * d j < 10 * n := by omega
     refine ⟨fun h => ?_, fun h => ?_⟩
     · have := Int.eq_zero_of_abs_lt_dvd ((rt1 hN _).mp h)
         (abs_lt.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
       omega
     · have h' : root (10 * n) (d j : ℤ) = root (10 * n) (5 * (n : ℤ)) := by
         have hm1 : root (10 * n) (5 * (n : ℤ)) = -1 := by
           rw [show 10 * n = 2 * (5 * n) by ring1]
           simpa [r_0, Nat.cast_mul] using r_ah (by omega : 0 < 5 * n) 0
         rw [hm1]; exact h
       have := Int.eq_zero_of_abs_lt_dvd ((rt_e hN _ _).mp h')
         (abs_lt.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
       omega
   have bW : ∀ r : Fin 5 → ℕ, (∀ j, 1 ≤ r j ∧ r j ≤ 29) →
       (∀ j, root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹ =
         root 60 (r j : ℤ) + (root 60 (r j : ℤ))⁻¹) →
       (∀ j, 6 * d j = n * r j) ∧
       (∑ j : Fin 5, cos (rp * (d j : ℝ) / (5 * (n : ℝ)))) =
         ∑ j : Fin 5, cos (rp * (r j : ℝ) / 30) := by
     intro r hr heq
     have h6 : ∀ j, 6 * d j = n * r j := fun j => by
       have h1 : root (60 * n) (6 * (d j : ℤ)) = root (10 * n) (d j : ℤ) := by
         simpa [show 6 * (10 * n) = 60 * n by ring1] using rml (by norm_num : 6 ≠ 0) (10 *
           n) (d j : ℤ)
       have h2 : root (60 * n) ((n : ℤ) * (r j : ℤ)) = root 60 (r j : ℤ) := by
         simpa [mul_comm n 60] using rml (by omega : n ≠ 0) 60 (r j : ℤ)
       have h3 := heq j; rw [← h1, ← h2] at h3
       have hd1 := (hd j).1; have hd2' : d j < 5 * n := by have := (hd j).2.1; omega
       have hr1 := (hr j).1; have hr2 := (hr j).2
       rcases (aie (r_n0 _ _) (r_n0 _ _)).mp h3 with hp|hm
       · have hnr : (n : ℤ) ≤ (n : ℤ) * (r j : ℤ) ∧ (n : ℤ) * (r j : ℤ) ≤ (n : ℤ) * 29 :=
           ⟨le_mul_of_one_le_right (by omega) (by omega),
            mul_le_mul_of_nonneg_left (by omega) (by omega)⟩
         have := Int.eq_zero_of_abs_lt_dvd ((rt_e (by omega) _ _).mp hp)
           (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
         exact_mod_cast (show 6 * (d j : ℤ) = (n : ℤ) * (r j : ℤ) by linarith)
       · rw [← r_ng] at hm
         have hnr : (n : ℤ) ≤ (n : ℤ) * (r j : ℤ) ∧ (n : ℤ) * (r j : ℤ) ≤ (n : ℤ) * 29 :=
           ⟨le_mul_of_one_le_right (by omega) (by omega),
            mul_le_mul_of_nonneg_left (by omega) (by omega)⟩
         have := Int.eq_zero_of_abs_lt_dvd ((rt_e (by omega) _ _).mp hm)
           (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
         linarith
     refine ⟨h6, sum_congr rfl fun j _ => ?_⟩
     congr 1; have hn' : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
     have h6' : 6 * (d j : ℝ) = (n : ℝ) * (r j : ℝ) := by exact_mod_cast h6 j
     field_simp; linarith
   have fC : ∀ (k : Fin 5) (g : Fin 5 → ℕ), g ∈ spAl →
       ((∀ j, root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹ =
           root 60 (shiftTuple k g j : ℤ) + (root 60 (shiftTuple k g j : ℤ))⁻¹) ∨
        (∀ j, root (10 * n) (d j : ℤ) + (root (10 * n) (d j : ℤ))⁻¹ =
           root 60 ((30 - shiftTuple k g j : ℕ) : ℤ) +
             (root 60 ((30 - shiftTuple k g j : ℕ) : ℤ))⁻¹)) →
       d ∈ sSt n := by
     intro k g hg cO
     have hgb : ∀ j, 1 ≤ g j ∧ g j ≤ 29 := by
       simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil,
         or_false] at hg
       rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
       all_goals intro j; fin_cases j <;> norm_num
     have bM : Bijective (fun j : Fin 5 => j + k) :=
       ⟨fun a b h => add_right_cancel h, fun y => ⟨y - k, sub_add_cancel y k⟩⟩
     rcases cO with hpos_eq|hneg_eq
     · obtain ⟨h6, _⟩ := bW _ (fun j => hgb (j + k)) hpos_eq
       have h6g : ∀ i : Fin 5, 6 * d (i - k) = n * g i := fun i => by
         simpa [shiftTuple] using h6 (i - k)
       have aD : ∀ i : Fin 5, d (i - k) % 2 = d (0 - k) % 2 := fun i =>
         (hd (i - k)).2.2.trans (hd (0 - k)).2.2.symm
       have hn6 : n % 6 = 0 := by
         have hg' := hg
         simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil,
           or_false] at hg'
         have e0 := h6g 0; have e1 := h6g 1; have e2 := h6g 2; have e3 := h6g 3
         have p1 := aD 1; have p2 := aD 2; have p3 := aD 3
         have hdv3 : ∀ a b : ℕ, 6 * a = n * b → b % 3 ≠ 0 → n % 3 = 0 := fun a b h hb => by
           have : (n * b) % 3 = 0 := by omega
           rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h1|h2 <;>
             (rw [mul_mod, ‹b % 3 = _›] at this; omega)
         have hdv2 : ∀ a b : ℕ, 6 * a = n * b → b % 2 = 1 → n % 2 = 0 := fun a b h hb => by
           have : (n * b) % 2 = 0 := by omega
           rw [mul_mod, hb] at this; omega
         have hdv2p : ∀ a b c u : ℕ, 6 * a = n * b → 6 * c = n * u → a % 2 = c % 2 →
             b % 4 ≠ u % 4 → b % 2 = 0 → u % 2 = 0 → n % 2 = 0 := fun a b c u h1 h2 hp h4 hb hu =>
               by
           by_contra ho
           have hnu : ((n : ℤ) * ((b : ℤ) - (u : ℤ))) % 4 = 0 := by
             have z1 : 6 * (a : ℤ) = (n : ℤ) * (b : ℤ) := by exact_mod_cast h1
             have z2 : 6 * (c : ℤ) = (n : ℤ) * (u : ℤ) := by exact_mod_cast h2
             rw [show (n : ℤ) * ((b : ℤ) - (u : ℤ)) = 6 * (a : ℤ) - 6 * (c : ℤ) by linarith]; omega
           have hbu : ((b : ℤ) - (u : ℤ)) % 4 = 2 := by omega
           rcases (show (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 by omega) with hn1|hn3 <;>
             (rw [Int.mul_emod, hbu] at hnu; omega)
         have hpick : ∀ g ∈ spAl, (∃ i : Fin 5, g i % 3 ≠ 0) ∧ ((∃ i : Fin 5, g i % 2 = 1) ∨
              (∃ i j : Fin 5, g i % 2 = 0 ∧ g j % 2 = 0 ∧ g i % 4 ≠ g j % 4)) := by
           intro g hgm
           simp only [spAl, sIn, sOt, cons_append,
             nil_append, List.mem_cons, not_mem_nil, or_false] at hgm
           rcases hgm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
           · exact ⟨⟨0, by simp⟩, Or.inr ⟨0, 2, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨2, by simp⟩, Or.inr ⟨0, 2, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨2, by simp⟩, Or.inr ⟨0, 3, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨2, by simp⟩, Or.inr ⟨0, 1, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨1, by simp⟩, Or.inl ⟨0, rfl⟩⟩
           · exact ⟨⟨3, by simp⟩, Or.inl ⟨2, rfl⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inl ⟨2, rfl⟩⟩
           · exact ⟨⟨1, by simp⟩, Or.inl ⟨2, rfl⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inl ⟨2, rfl⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inr ⟨0, 2, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inr ⟨0, 1, rfl, rfl, by simp⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inl ⟨0, rfl⟩⟩
           · exact ⟨⟨0, by simp⟩, Or.inl ⟨0, rfl⟩⟩
           · exact ⟨⟨1, by simp⟩, Or.inl ⟨0, rfl⟩⟩
         obtain ⟨⟨i3, hi3⟩, ⟨i₂, hi₂⟩ | ⟨ia, ib, ha, hb, hab⟩⟩ := hpick g hg
         · have := hdv3 _ _ (h6g i3) hi3; have := hdv2 _ _ (h6g i₂) hi₂; omega
         · have := hdv3 _ _ (h6g i3) hi3
           have := hdv2p _ _ _ _ (h6g ia) (h6g ib) ((aD ia).trans (aD ib).symm) hab ha hb; omega
       have bE : d = shiftTuple k (fun j => (n / 6) * g j) := by
         funext j; have := h6 j; dsimp only [shiftTuple] at this ⊢
         have hnq : n = 6 * (n / 6) := by omega
         exact eq_of_mul_eq_mul_left (by omega : 0 < 6) (by rw [hnq] at this; linarith)
       dsimp only [sSt]; rw [if_pos hn6]
       refine mem_image.mpr ⟨(k, g), mem_product.mpr ⟨mem_univ k,
         mem_filter.mpr ⟨mem_toFinset.mpr hg, fun j => ?_⟩⟩, bE.symm⟩
       have pj := aD j; have dj : d (j - k) = (n / 6) * g j := by rw [bE]; simp [shiftTuple]
       have d0 : d (0 - k) = (n / 6) * g 0 := by rw [bE]; simp [shiftTuple]
       rwa [← dj, ← d0]
     · exfalso
       obtain ⟨_, hsc⟩ := bW _ (fun j => by
         dsimp only [shiftTuple]; have := hgb (j + k); omega) hneg_eq
       have hneg_sum : (∑ j : Fin 5, cos (rp * ((30 - shiftTuple k g j : ℕ) : ℝ) / 30)) =
           -(∑ i : Fin 5, cos (rp * (g i : ℝ) / 30)) := by
         rw [← sum_neg_distrib, ← sum_bijective _ bM _
           (fun i => -cos (rp * (g i : ℝ) / 30)) (fun _ => rfl)]
         refine sum_congr rfl fun j _ => ?_
         dsimp [shiftTuple]; rw [Nat.cast_sub (by have := hgb (j + k); omega),
           show rp * ((30 : ℕ) - (g (j + k) : ℝ)) / 30 =
             rp - rp * (g (j + k) : ℝ) / 30 by push_cast; ring1, cos_pi_sub]
       have := sporadic_cos_pos hg; linarith
   simp only [aSp, mem_union]; rcases pentagonal_ten_term_classification hN hzpow hzne hsum with
     h55 | h25 | ⟨k, g, hg, hc⟩ | ⟨k, g, hg, hc⟩ | ⟨k, g, hg, hc⟩
   · obtain ⟨d₀, hd₀, rfl⟩ := fivePlusFive_concentric hn (fun j => ⟨(hd j).1, (hd j).2.1⟩) aE h55
     exact Or.inl (Or.inl (mem_image.mpr ⟨d₀, hd₀, rfl⟩))
   · rcases fiveTwoCycles_classify hn hd aE h25 with ⟨d₀, hd₀, rfl⟩ | ⟨hev, k, s, hs, rfl⟩
     · exact Or.inl (Or.inl (mem_image.mpr ⟨d₀, hd₀, rfl⟩))
     · left; right; dsimp [dSt]; rw [if_pos hev]
       exact mem_image.mpr ⟨(k, s), mem_product.mpr ⟨mem_univ k, hs⟩, rfl⟩
   · exact Or.inr (fC k g ((m8 g).mp (Or.inl hg)) hc)
   · exact Or.inr (fC k g ((m8 g).mp (Or.inr hg)) hc)
   · exfalso
     have hgb : ∀ j, 1 ≤ shiftTuple k g j ∧ shiftTuple k g j ≤ 29 := by
       simp only [sporadicThreeZero, List.mem_cons, not_mem_nil, or_false] at hg
       rcases hg with rfl|rfl|rfl|rfl <;>
         (intro j; dsimp [shiftTuple]; generalize j + k = i; fin_cases i <;> norm_num)
     obtain ⟨_, hsc⟩ := bW _ hgb hc; have bM : Bijective (fun j : Fin 5 => j + k) :=
       ⟨fun a b h => add_right_cancel h, fun y => ⟨y - k, sub_add_cancel y k⟩⟩
     have h0 : (∑ j : Fin 5, cos (rp * (shiftTuple k g j : ℝ) / 30)) = 0 := by
       dsimp [shiftTuple]; rw [sum_bijective _ bM _ (fun i => cos (rp * (g i : ℝ) / 30))
         (fun _ => rfl)]
       exact sporadic_zero_cos_zero hg
     linarith
 · simp only [aSp, mem_union]
   rintro ((hc | hd) | hs)
   · rcases mem_image.mp hc with ⟨d₀, hd₀, rfl⟩
     obtain ⟨h1, h2⟩ := mem_Icc.mp hd₀; have h2' : d₀ ≤ 5 * n - 1 := le_trans h2 (by omega)
     refine ⟨fun _ => ⟨h1, h2', rfl⟩, ?_, ?_⟩
     · rw [← sum_mul, j8 2 (by omega), zero_mul]
     · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       have hpos_arg : 0 < rp * (d₀ : ℝ) / (5 * (n : ℝ)) := by positivity
       refine mul_pos (by norm_num) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ?_⟩)
       rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
       have := mul_lt_mul_of_pos_left (show 2 * (d₀ : ℝ) < 5 * n by exact_mod_cast (show 2 *
                                                                     d₀ < 5 * n by omega)) pi_pos
       linarith
   · dsimp only [dSt] at hd; by_cases hev : n % 2 = 0; swap
     · simp [hev] at hd
     rw [if_pos hev] at hd; rcases mem_image.mp hd with ⟨⟨k, s⟩, hks, rfl⟩
     have hs := (mem_product.mp hks).2; simp only [dCan, mem_filter, mem_Icc] at hs; rw [k8]
     have hdv := diamTuple_valid (m := n / 2) (s := s) (by omega) (by omega) (by omega) hs.2.1
       ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
     rwa [show 2 * (n / 2) = n by omega] at hdv
   · dsimp only [sSt] at hs; by_cases h6 : n % 6 = 0; swap
     · simp [h6] at hs
     rw [if_pos h6] at hs; rcases mem_image.mp hs with ⟨⟨k, g⟩, hkg, rfl⟩
     obtain ⟨hg, aD⟩ := mem_filter.mp (mem_product.mp hkg).2
     have hgm : g ∈ spAl := mem_toFinset.mp hg; rw [k8]; set q := n / 6
     have hnq : n = 6 * q := by omega
     have hq1 : 1 ≤ q := by omega
     have hgb : ∀ j, 1 ≤ g j ∧ g j ≤ 29 := by
       simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil,
         or_false] at hgm
       rcases hgm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
       all_goals intro j; fin_cases j <;> norm_num
     refine ⟨fun j => ⟨Nat.le_trans (by omega) (Nat.mul_le_mul_left q (hgb j).1),
                                         Nat.le_sub_one_of_lt
       (by linarith [Nat.mul_lt_mul_of_pos_left (show g j < 30 by have := (hgb j).2; omega) hq1]),
       aD j⟩,
       ?_, ?_⟩
     · have hrt : ∀ j, root (10 * n) ((q * g j : ℕ) : ℤ) = root 60 (g j : ℤ) := fun j => by
         rw [hnq, show 10 * (6 * q) = q * 60 by ring1]; push_cast
         exact rml (by omega : q ≠ 0) 60 (g j : ℤ)
       simp_rw [hrt]; exact m9 hgm
     · have hcs : ∀ j, rp * ((q * g j : ℕ) : ℝ) / (5 * (n : ℝ)) =
           rp * (g j : ℝ) / 30 := fun j => by
         have hq' : (q : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
         rw [show n = 6 * q by omega]; push_cast; field_simp; ring1
       simp_rw [hcs]; exact sporadic_cos_pos hgm
private lemma supportTuple_card {n : ℕ} (hn : 1 ≤ n) :
   (aSp n).card = (if n % 2 = 1 then (5 * n - 1) / 2
      else if n % 6 = 0 then 15 * n + 34
      else if n % 4 = 2 then 15 * n - 16
      else 15 * n - 36) ∧
   ((aSp n).filter (InPentagonDisk n)).card = (if n % 2 = 1 then (3 * n + 1) / 2
      else if n % 6 = 0 then (if n % 12 = 0 then 4 * n + 45 else 4 * n + 25)
      else 4 * n) ∧
   ((aSp n).filter (SDk n)).card = (if n % 2 = 1 then (n + 1) / 2
      else if n % 6 = 0 then (if n % 12 = 0 then n / 2 + 25 else n / 2 + 15)
      else n / 2) := by
 have mV : ∀ g ∈ spAl, ¬ (∀ j : Fin 5, g j = g 0) := by
   intro g hg h; have h1 := h 1; have h2 := h 2
   simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil, or_false] at hg
   rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   all_goals (dsimp only [isValue, cons_val_zero, cons_val_one, Matrix.cons_val] at h1 h2; omega)
 have kB : ∀ q : ℕ, 1 ≤ q → ∀ (k₁ k₂ : Fin 5) (g₁ g₂ : Fin 5 → ℕ), g₁ ∈ spAl → g₂ ∈ spAl →
       shiftTuple k₁ (fun j => q * g₁ j) = shiftTuple k₂ (fun j => q * g₂ j) →
       k₁ = k₂ ∧ g₁ = g₂ := by
   intro q hq k₁ k₂ g₁ g₂ hg₁ hg2 heq
   have hsh : ∀ j : Fin 5, g₁ (j + (k₁ - k₂)) = g₂ j := fun j => by
     have := congr_fun heq (j - k₂); dsimp [shiftTuple] at this
     rw [sub_add_cancel, show j - k₂ + k₁ = j + (k₁ - k₂) by abel] at this
     exact eq_of_mul_eq_mul_left (by omega) this
   set δ : Fin 5 := k₁ - k₂
   have h0 := hsh 0; have h1 := hsh 1; have h2 := hsh 2; have h3 := hsh 3; have h4 := hsh 4
   have hδ0 : δ = 0 := by
     by_contra hne
     have bM : Bijective (fun j : Fin 5 => j + δ) :=
       ⟨fun a b h => add_right_cancel h, fun y => ⟨y - δ, sub_add_cancel y δ⟩⟩
     let code : (Fin 5 → ℕ) → ℕ := fun g => ∑ j : Fin 5, (g j + 1000 * g j ^ 2)
     have mE : code g₁ = code g₂ := by
       dsimp only [code]; have := Equiv.sum_comp (addRight δ) (fun j => g₁ j + 1000 * g₁ j ^ 2)
       dsimp only [coe_addRight] at this; simp_rw [hsh] at this; exact this.symm
     have jK : (spAl.map code).Nodup := by
       simp only [spAl, sIn, sOt, code, sum_univ_five,
         List.map_cons, map_append, map_nil, isValue, cons_val_zero,
         cons_val_one, Matrix.cons_val]
       norm_num
     have hg_eq : g₁ = g₂ :=
       (List.nodup_map_iff_inj_on (List.Nodup.of_map code jK)).mp jK g₁ hg₁ g₂ hg2 mE
     subst hg_eq
     simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil,
       or_false] at hg₁
     rcases hg₁ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
       (have h0' := h0; have h1' := h1; have h2' := h2; have hne' : δ.val ≠ 0 := fun h =>
         hne (Fin.ext h)
        clear_value δ; clear hsh h0 h1 h2 h3 h4 mE bM hne heq
        fin_cases δ <;>
          (simp only [zero_eta, mk_one, reduceFinMk, isValue, reduceAdd, zero_add, cons_val_zero,
          cons_val_one, Matrix.cons_val] at h0' h1' h2' hne'; omega))
   have hk : k₁ = k₂ := sub_eq_zero.mp hδ0
   refine ⟨hk, funext fun j => by simpa [hδ0] using hsh j⟩
 have cU : Disjoint (cM n) (dSt n) := by
   refine disjoint_left.mpr fun d hc hd => ?_
   rcases mem_image.mp hc with ⟨d₀, _, rfl⟩
   dsimp only [dSt] at hd; by_cases hev : n % 2 = 0; swap
   · simp [hev] at hd
   rw [if_pos hev] at hd; rcases mem_image.mp hd with ⟨⟨k, s⟩, hks, heq⟩
   have hs := (mem_product.mp hks).2; have hm1 : 1 ≤ n / 2 := by omega
   have e0 : diamTuple (n / 2) s 0 = d₀ := by simpa [shiftTuple] using congr_fun heq (-k)
   have e3 : diamTuple (n / 2) s 3 = d₀ := by simpa [shiftTuple] using congr_fun heq (3 - k)
   have h0 : diamTuple (n / 2) s 0 = 5 * (n / 2) := (dm5m hm1 hs 0).mpr (Or.inl rfl)
   have h3 := (dm5m hm1 hs 3).mp (e3.trans (e0.symm.trans h0)); simp at h3
 have jE : Disjoint (cM n) (sSt n) := by
   refine disjoint_left.mpr fun d hc hs => ?_
   rcases mem_image.mp hc with ⟨d₀, _, rfl⟩
   dsimp only [sSt] at hs; by_cases h6 : n % 6 = 0; swap
   · simp [h6] at hs
   rw [if_pos h6] at hs; rcases mem_image.mp hs with ⟨⟨k, g⟩, hkg, heq⟩
   have hgm := mem_toFinset.mp (mem_filter.mp (mem_product.mp hkg).2).1
   refine mV g hgm fun j => ?_
   have ej : (n / 6) * g j = d₀ := by simpa [shiftTuple] using congr_fun heq (j - k)
   have e0 : (n / 6) * g 0 = d₀ := by simpa [shiftTuple] using congr_fun heq (0 - k)
   exact eq_of_mul_eq_mul_left (by omega : 0 < n / 6) (ej.trans e0.symm)
 have jD : Disjoint (dSt n) (sSt n) := by
   refine disjoint_left.mpr fun d hd hs => ?_
   dsimp only [dSt] at hd; dsimp only [sSt] at hs
   by_cases hev : n % 2 = 0; swap; · simp [hev] at hd
   by_cases h6 : n % 6 = 0; swap; · simp [h6] at hs
   rw [if_pos hev] at hd; rw [if_pos h6] at hs; rcases mem_image.mp hd with ⟨⟨k₁, s⟩, hks, rfl⟩
   rcases mem_image.mp hs with ⟨⟨k₂, g⟩, hkg, heq⟩
   have hsm := (mem_product.mp hks).2
   have hgm := mem_toFinset.mp (mem_filter.mp (mem_product.mp hkg).2).1; set q := n / 6
   have eZ : n / 2 = 3 * q := by omega
   have hq1 : 1 ≤ q := by omega
   have hm1 : 1 ≤ n / 2 := by omega
   have h15 : g (-k₁ + k₂) = 15 := by
     have h := congr_fun heq (-k₁); dsimp [shiftTuple] at h
     rw [neg_add_cancel, (dm5m hm1 hsm 0).mpr (Or.inl rfl), eZ] at h
     exact eq_of_mul_eq_mul_left hq1 (by linarith)
   have mS : (∃ i₁ i₂ : Fin 5, i₁ ≠ i₂ ∧ g i₁ = 15 ∧ g i₂ = 15) ∧ (∀ i, g i ≠ 3) := by
     set u := -k₁ + k₂
     simp only [spAl, sIn, sOt, cons_append, nil_append, List.mem_cons, not_mem_nil,
       or_false] at hgm
     have vn : ∀ (g : Fin 5 → ℕ) m, (g 0 == m) = false → (g 1 == m) = false → (g 2 == m) = false →
         (g 3 == m) = false → (g 4 == m) = false → ∀ x, g x ≠ m :=
       fun _ _ a b c d e x => ne_of_beq_false (by fin_cases x <;> assumption)
     rcases hgm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
     all_goals first
       | exact (vn _ 15 rfl rfl rfl rfl rfl u h15).elim
       | (refine ⟨?_, vn _ 3 rfl rfl rfl rfl rfl⟩
          first | exact ⟨2, 4, by simp, rfl, rfl⟩ | exact ⟨2, 3, by simp, rfl, rfl⟩)
   obtain ⟨⟨i₁, i₂, hine, hi1, hi2⟩, hge6⟩ := mS
   have d1 : diamTuple (n / 2) s (i₁ - k₂ + k₁) = 5 * (n / 2) := by
     have := congr_fun heq (i₁ - k₂); dsimp [shiftTuple] at this
     rw [sub_add_cancel, hi1] at this; omega
   have d2 : diamTuple (n / 2) s (i₂ - k₂ + k₁) = 5 * (n / 2) := by
     have := congr_fun heq (i₂ - k₂); dsimp [shiftTuple] at this
     rw [sub_add_cancel, hi2] at this; omega
   have hs_02 : s = 0 ∨ s = -2 * (n / 2 : ℤ) := by
     have c1 := (dm5m hm1 hsm _).mp d1; have c2 := (dm5m hm1 hsm _).mp d2
     rcases c1 with h1|⟨rfl, _⟩|⟨rfl, _⟩
     · rcases c2 with h2|⟨rfl, _⟩|⟨rfl, _⟩
       · exact absurd (by calc i₁ = i₁ - k₂ + k₁ - k₁ + k₂ := by abel
           _ = i₂ - k₂ + k₁ - k₁ + k₂ := by rw [h1, h2]
           _ = i₂ := by abel) hine
       · exact Or.inl rfl
       · exact Or.inr rfl
     · exact Or.inl rfl
     · exact Or.inr rfl
   have hd3 : diamTuple (n / 2) s 3 = 3 * q := by
     have fe := fEe (m := n / 2)
     rcases hs_02 with rfl|rfl <;>
       (rw [dm_e]; dsimp only [dRw, isValue, cons_val_zero, cons_val_one, Matrix.cons_val])
     · rw [(fe _).1 (by omega) (by omega)]; omega
     · rw [(fe _).2.1 (by omega) (by omega)]; omega
   have kS := congr_fun heq (3 - k₁); dsimp [shiftTuple] at kS; rw [sub_add_cancel, hd3] at kS
   exact hge6 (3 - k₁ + k₂) (eq_of_mul_eq_mul_left hq1 (by linarith))
 have aX : ∀ (k : Fin 5) (d : Fin 5 → ℕ),
     InPentagonDisk n (shiftTuple k d) ↔ InPentagonDisk n d := fun k d =>
   ⟨fun h j => by have := h (j - k); dsimp [shiftTuple] at this; rwa [sub_add_cancel,
                   show j - k + 1 + k = j + 1 by abel] at this,
    fun h j => by have := h (j + k); dsimp [shiftTuple]; rwa [show j + 1 + k = j + k + 1 by abel]⟩
 have cC : ∀ (k : Fin 5) (d : Fin 5 → ℕ), SDk n (shiftTuple k d) ↔ SDk n d := fun k d =>
   ⟨fun h j => by have := h (j - k); dsimp [shiftTuple] at this; rwa [sub_add_cancel,
                   show j - k + 2 + k = j + 2 by abel] at this,
    fun h j => by have := h (j + k); dsimp [shiftTuple]; rwa [show j + 2 + k = j + k + 2 by abel]⟩
 have b7 : Injective (fun (d₀ : ℕ) (_ : Fin 5) => d₀) := fun a b h => congr_fun h 0
 have nU : (cM n).card = (5 * n - 1) / 2 := by
   dsimp [cM]; rw [card_image_of_injective _ b7, card_Icc]; omega
 have kN : ((cM n).filter (InPentagonDisk n)).card = (3 * n + 1) / 2 := by
   have heq : (cM n).filter (InPentagonDisk n) =
       (Icc n ((5 * n - 1) / 2)).image (fun d₀ _ => d₀) := by
     ext d; simp only [cM, mem_filter, mem_image, mem_Icc]
     refine ⟨?_, ?_⟩
     · rintro ⟨⟨d₀, ⟨h1, h2⟩, rfl⟩, hp⟩
       have h0 := hp 0; dsimp [InPentagonDisk, SDk] at h0; exact ⟨d₀, ⟨by omega, h2⟩, rfl⟩
     · rintro ⟨d₀, ⟨h1, h2⟩, rfl⟩
       exact ⟨⟨d₀, ⟨by omega, h2⟩, rfl⟩, fun _ => by dsimp [InPentagonDisk, SDk]; omega⟩
   rw [heq, card_image_of_injective _ b7, card_Icc]; omega
 have kM : ((cM n).filter (SDk n)).card = (n + 1) / 2 := by
   have heq : (cM n).filter (SDk n) =
       (Icc (2 * n) ((5 * n - 1) / 2)).image (fun d₀ _ => d₀) := by
     ext d; simp only [cM, mem_filter, mem_image, mem_Icc]
     refine ⟨?_, ?_⟩
     · rintro ⟨⟨d₀, ⟨_, h2⟩, rfl⟩, hp⟩; have h0 := hp 0; dsimp [InPentagonDisk,
         SDk] at h0; exact ⟨d₀, ⟨by omega, h2⟩, rfl⟩
     · rintro ⟨d₀, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨d₀, ⟨by omega, h2⟩, rfl⟩,
                                                    fun _ => by dsimp [InPentagonDisk, SDk]; omega⟩
   rw [heq, card_image_of_injective _ b7, card_Icc]; omega
 have b6 : (dSt n).card = (if n % 2 = 1 then 0 else if n % 4 = 2 then 5 * (5 * (n / 2) - 3)
        else 5 * (5 * (n / 2) - 7)) ∧
     ((dSt n).filter (InPentagonDisk n)).card = (if n % 2 = 1 then 0 else 5 * (n / 2)) ∧
     ((dSt n).filter (SDk n)).card = 0 := by
   by_cases hev : n % 2 = 0
   · set m := n / 2; have hm1 : 1 ≤ m := by omega
     have gP : ¬ (n % 2 = 1) := by omega
     have eL : (dCan m).card = if m % 2 = 1 then 5 * m - 3 else 5 * m - 7 := by
       let E : Finset ℤ := (range (5 * m - 1)).image (fun t : ℕ => -4 * (m : ℤ) + 2 + 2 * (t : ℤ))
       have fN : E.card = 5 * m - 1 :=
         (card_image_of_injective _ (fun a b h => by omega)).trans (Finset.card_range _)
       have dS : ∀ s : ℤ, s ∈ E ↔ -4 * (m : ℤ) + 1 ≤ s ∧ s ≤ 6 * (m : ℤ) - 1 ∧ s % 2 = 0 := by
         intro s; simp only [E, mem_image, mem_range]
         refine ⟨by rintro ⟨t, ht, rfl⟩; omega, fun ⟨a, b, c⟩ =>
           ⟨((s + 4 * m - 2) / 2).toNat, by omega, by omega⟩⟩
       by_cases hmo : m % 2 = 1
       · rw [if_pos hmo]
         have aB : ({2 * (m : ℤ), 4 * (m : ℤ)} : Finset ℤ) ⊆ E := by
           intro x hx; simp only [mem_insert, mem_singleton] at hx
           rw [dS]; rcases hx with rfl|rfl <;> omega
         have heq : dCan m = E \ {2 * (m : ℤ), 4 * (m : ℤ)} := by
           ext s; simp only [dCan, mem_filter, mem_Icc, mem_sdiff,
             dS, mem_insert, mem_singleton]; omega
         rw [heq, card_sdiff_of_subset aB, fN, card_pair (by omega)]; omega
       · rw [if_neg hmo]
         have hm2 : 2 ≤ m := by omega
         let B : Finset ℤ := {-3 * (m : ℤ), -(m : ℤ), 2 * (m : ℤ), 3 * (m : ℤ), 4 * (m : ℤ),
           5 * (m : ℤ)}
         have aB : B ⊆ E := by
           intro x hx; simp only [B, mem_insert, mem_singleton] at hx
           rw [dS]; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
         have hBc : B.card = 6 := by
           dsimp [B]
           repeat rw [card_insert_of_notMem (by simp; omega)]
           simp
         have heq : dCan m = E \ B := by
           ext s; simp only [B, dCan, mem_filter, mem_Icc, mem_sdiff,
             dS, mem_insert, mem_singleton]; omega
         rw [heq, card_sdiff_of_subset aB, fN, hBc]; omega
     have aG : (dSt n).card = 5 * (dCan m).card := by
       dsimp [dSt]; rw [if_pos hev,
         card_image_of_injOn (by simpa [coe_product] using e9 hm1), card_product]
       simp [m]
     have hpent : ((dSt n).filter (InPentagonDisk n)).card = 5 * m := by
       let C_in : Finset ℤ := (range m).image (fun t : ℕ => 2 * (t : ℤ))
       have eK : C_in ⊆ dCan m := by
         intro s hs; rcases mem_image.mp hs with ⟨t, ht, rfl⟩
         rw [mem_range] at ht; simp only [dCan, mem_filter, mem_Icc]; omega
       have heq : (dSt n).filter (InPentagonDisk n) = ((univ : Finset (Fin 5)) ×ˢ C_in).image
             (fun p => shiftTuple p.1 (diamTuple m p.2)) := by
         ext d; dsimp only [dSt, m]; rw [if_pos hev]
         simp only [mem_filter, mem_image, mem_product, mem_univ, true_and]
         refine ⟨?_, ?_⟩
         · rintro ⟨⟨⟨k, s⟩, hs, rfl⟩, hp⟩
           rw [aX, show InPentagonDisk n = InPentagonDisk (2 *
             m) from congr_arg InPentagonDisk (by omega), (e8 hm1 hs).1] at hp
           have hse : s % 2 = 0 := (mem_filter.mp hs).2.1
           exact ⟨(k, s), mem_image.mpr ⟨(s / 2).toNat, mem_range.mpr (by omega), by omega⟩, rfl⟩
         · rintro ⟨⟨k, s⟩, hs, rfl⟩
           have hsc := eK hs; rcases mem_image.mp hs with ⟨t, ht, rfl⟩
           rw [mem_range] at ht
           refine ⟨⟨(k, _), hsc, rfl⟩, ?_⟩
           have hnm : n = 2 * m := by omega
           dsimp only
           rw [aX, show InPentagonDisk n = InPentagonDisk (2 *
             m) from congr_arg InPentagonDisk hnm, (e8 hm1 hsc).1]; omega
       have gX : InjOn (fun p : Fin 5 × ℤ => shiftTuple p.1 (diamTuple m p.2))
           ((univ : Finset (Fin 5)) ×ˢ C_in : Set (Fin 5 × ℤ)) :=
         InjOn.mono (Set.prod_mono_right (coe_subset.mpr eK)) (e9 hm1)
       rw [heq, card_image_of_injOn (by rw [coe_product]; exact gX),
         card_product, card_image_of_injective _ (fun a b h => by omega)]
       simp
     have hstar : ((dSt n).filter (SDk n)).card = 0 := by
       rw [card_eq_zero, Finset.filter_eq_empty_iff]
       intro d hd; dsimp [dSt] at hd; rw [if_pos hev] at hd
       rcases mem_image.mp hd with ⟨⟨k, s⟩, hks, rfl⟩
       dsimp only; rw [cC, show SDk n = SDk (2 * m) from congr_arg SDk (by omega)]
       exact (e8 hm1 (mem_product.mp hks).2).2
     refine ⟨?_, by rw [if_neg gP, hpent], hstar⟩
     rw [if_neg gP, aG, eL]; have : (n % 4 = 2) ↔ (m % 2 = 1) := by omega
     by_cases hm' : m % 2 = 1
     · rw [if_pos (this.mpr hm'), if_pos hm']
     · rw [if_neg (fun h => hm' (this.mp h)), if_neg hm']
   · have ho : n % 2 = 1 := by omega
     simp [dSt, ho]
 have bX : (sSt n).card = (if n % 6 = 0 then (if n % 12 = 0 then 70 else 50) else 0) ∧
     ((sSt n).filter (InPentagonDisk n)).card =
       (if n % 6 = 0 then (if n % 12 = 0 then 45 else 25) else 0) ∧
     ((sSt n).filter (SDk n)).card =
       (if n % 6 = 0 then (if n % 12 = 0 then 25 else 15) else 0) := by
   by_cases h6 : n % 6 = 0
   · set q := n / 6
     have hq1 : 1 ≤ q := by omega
     have hnq : n = 6 * q := by omega
     have bY : ∀ (P : (Fin 5 → ℕ) → Prop) [DecidablePred P], (∀ k d, P (shiftTuple k d) ↔ P d) →
         ((sSt n).filter P).card = 5 * (spAl.toFinset.filter (fun g =>
             (∀ j, (q * g j) % 2 = (q * g 0) % 2) ∧ P (fun j => q * g j))).card := by
       intro P _ hPsh
       set G := spAl.toFinset.filter (fun g =>
         (∀ j, (q * g j) % 2 = (q * g 0) % 2) ∧ P (fun j => q * g j))
       have heq : (sSt n).filter P = ((univ : Finset (Fin 5)) ×ˢ G).image
             (fun p => shiftTuple p.1 (fun j => q * p.2 j)) := by
         ext d; dsimp [sSt, q]; rw [if_pos h6]
         simp only [G, mem_filter, mem_image, mem_product, mem_univ, true_and]
         refine ⟨?_, ?_⟩
         · rintro ⟨⟨⟨k, g⟩, ⟨hg, hp⟩, rfl⟩, hP⟩
           exact ⟨(k, g), ⟨hg, hp, (hPsh k _).mp hP⟩, rfl⟩
         · rintro ⟨⟨k, g⟩, ⟨hg, hp, hP⟩, rfl⟩
           exact ⟨⟨(k, g), ⟨hg, hp⟩, rfl⟩, (hPsh k _).mpr hP⟩
       rw [heq, card_image_of_injOn, card_product]; · simp
       rintro ⟨k₁, g₁⟩ h₁ ⟨k₂, g₂⟩ h₂ he
       have m1 := mem_toFinset.mp (mem_filter.mp (mem_product.mp h₁).2).1
       have m2 := mem_toFinset.mp (mem_filter.mp (mem_product.mp h₂).2).1
       obtain ⟨ek, eg⟩ := kB q hq1 k₁ k₂ g₁ g₂ m1 m2 he; exact Prod.ext ek eg
     have nH : spAl.Nodup := by
       have hm : (spAl.map (fun g => g 0 + 100 * g 1 + 10000 * g 2)).Nodup := by
         simp only [spAl, sIn, sOt, map_append,
           List.map_cons, map_nil, isValue, cons_val_zero, cons_val_one,
           Matrix.cons_val]
         norm_num
       exact List.Nodup.of_map _ hm
     have dW : ∀ (Q : (Fin 5 → ℕ) → Prop) [DecidablePred Q], (spAl.toFinset.filter Q).card =
           (spAl.map (fun g => if Q g then 1 else 0)).sum := by
       intro Q _
       have hL : ∀ L : List (Fin 5 → ℕ), L.Nodup →
           (L.toFinset.filter Q).card = (L.map (fun g => if Q g then 1 else 0)).sum := by
         intro L hnd; induction L with
         | nil => simp
         | cons a tl ih =>
           obtain ⟨hna, hntl⟩ := List.nodup_cons.mp hnd
           rw [List.toFinset_cons, Finset.filter_insert]; split_ifs with hQ
           · rw [card_insert_of_notMem (fun h => hna (mem_toFinset.mp
               (mem_filter.mp h).1)), ih hntl, List.map_cons, if_pos hQ, List.sum_cons]
             omega
           · rw [ih hntl, List.map_cons, if_neg hQ, List.sum_cons, zero_add]
       exact hL spAl nH
     have cS : ∀ g : Fin 5 → ℕ, (∀ j : Fin 5, (q * g j) % 2 = (q * g 0) % 2) ↔
           (q % 2 = 0 ∨ (g 1 % 2 = g 0 % 2 ∧ g 2 % 2 = g 0 % 2 ∧
             g 3 % 2 = g 0 % 2 ∧ g 4 % 2 = g 0 % 2)) := fun g => by
       by_cases hqe : q % 2 = 0
       · simp only [hqe, true_or, iff_true]; intro j; have h0 : ∀ a : ℕ, (q * a) % 2 = 0 :=
           fun a => by rw [mul_mod, hqe, zero_mul, Nat.zero_mod]
         rw [h0, h0]
       · simp only [hqe, false_or]
         have h1 : ∀ j, (q * g j) % 2 = g j % 2 :=
           fun j => by rw [mul_mod, show q % 2 = 1 by omega, one_mul, Nat.mod_mod]
         simp_rw [h1]; exact ⟨fun h => ⟨h 1, h 2, h 3, h 4⟩, fun ⟨a, b, c, d⟩ j => by
           fin_cases j <;> simp [a, b, c, d]⟩
     have hsc : ∀ a b, q * a ≤ q * b ↔ a ≤ b := fun _ _ => Nat.mul_le_mul_left_iff hq1
     have fQ : ∀ g, InPentagonDisk n (fun j => q * g j) ↔ InPentagonDisk 6 g := fun g =>
       forall_congr' fun j => by dsimp only [InPentagonDisk]; simp only [hnq,
         show 2*(6*q) = q*12 by ring1, show 8*(6*q) = q*48 by ring1, ← mul_add, hsc]
     have fP : ∀ g, SDk n (fun j => q * g j) ↔ SDk 6 g := fun g =>
       forall_congr' fun j => by dsimp only [SDk]; simp only [hnq,
         show 4*(6*q) = q*24 by ring1, show 6*(6*q) = q*36 by ring1, ← mul_add, hsc]
     let pb : (Fin 5 → ℕ) → Bool := fun g =>
       (g 1 % 2 == g 0 % 2) && (g 2 % 2 == g 0 % 2) && (g 3 % 2 == g 0 % 2) && (g 4 % 2 == g 0 % 2)
     let chk : ℕ → ℕ → ℕ → ℕ → Bool := fun lo hi a b =>
       Nat.ble lo (a + b) && Nat.ble a (b + lo) && Nat.ble b (a + lo) && Nat.ble (a + b) hi
     let db1 : (Fin 5 → ℕ) → Bool := fun g =>
       chk 12 48 (g 0) (g 1) && chk 12 48 (g 1) (g 2) && chk 12 48 (g 2) (g 3) &&
       chk 12 48 (g 3) (g 4) && chk 12 48 (g 4) (g 0)
     let db2 : (Fin 5 → ℕ) → Bool := fun g =>
       chk 24 36 (g 0) (g 2) && chk 24 36 (g 1) (g 3) && chk 24 36 (g 2) (g 4) &&
       chk 24 36 (g 3) (g 0) && chk 24 36 (g 4) (g 1)
     have hpb : ∀ g, (g 1 % 2 = g 0 % 2 ∧ g 2 % 2 = g 0 % 2 ∧ g 3 % 2 = g 0 % 2 ∧
         g 4 % 2 = g 0 % 2) ↔ pb g = true := fun g => by
       simp only [pb, Bool.and_eq_true, beq_iff_eq, and_assoc]
     have hchk : ∀ lo hi a b,
         (lo ≤ a + b ∧ a ≤ b + lo ∧ b ≤ a + lo ∧ a + b ≤ hi) ↔ chk lo hi a b = true :=
       fun _ _ _ _ => by simp only [chk, Bool.and_eq_true, Nat.ble_eq, and_assoc]
     have hd1 : ∀ g, InPentagonDisk 6 g ↔ db1 g = true := fun g => by
       dsimp only [InPentagonDisk, reduceMul]; simp_rw [hchk]
       simp only [db1, Bool.and_eq_true, and_assoc]
       exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩,
         fun ⟨a, b, c, d, e⟩ j => by fin_cases j <;> assumption⟩
     have hd2 : ∀ g, SDk 6 g ↔ db2 g = true := fun g => by
       dsimp only [SDk, reduceMul]; simp_rw [hchk]; simp only [db2, Bool.and_eq_true, and_assoc]
       exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩,
         fun ⟨a, b, c, d, e⟩ j => by fin_cases j <;> assumption⟩
     have hev : ∀ (f : (Fin 5 → ℕ) → Bool) (a b : ℕ), (sIn.map (fun g => cond (f g) 1 0)).sum = a →
         (sOt.map (fun g => cond (f g) 1 0)).sum = b →
         5 * (spAl.map (fun g => if f g = true then 1 else 0)).sum = 5 * (a + b) :=
       fun f a b ha hb => by
         have hc : ∀ xs : List (Fin 5 → ℕ), (xs.map (fun g => if f g = true then 1 else 0)).sum =
             (xs.map (fun g => cond (f g) 1 0)).sum :=
           fun xs => congr_arg List.sum (List.map_congr_left fun g _ => by cases f g <;> rfl)
         rw [spAl, map_append, List.sum_append, hc, hc, ha, hb]
     have hq12 : (n % 12 = 0) ↔ (q % 2 = 0) := by omega
     have c1 : (sSt n).card = if q % 2 = 0 then 70 else 50 := by
       have := bY (fun _ => True) (fun _ _ => Iff.rfl)
       rw [Finset.filter_true] at this; rw [this, dW]; simp_rw [and_true, cS, hpb]
       by_cases hqe : q % 2 = 0
       · simp only [hqe, true_or, ↓reduceIte]; rfl
       · simp only [hqe, false_or, ↓reduceIte]; exact hev pb 5 5 rfl rfl
     have c2 : ((sSt n).filter (InPentagonDisk n)).card = if q % 2 = 0 then 45 else 25 := by
       rw [bY _ aX, dW]; simp_rw [cS, hpb, fQ, hd1]
       by_cases hqe : q % 2 = 0
       · simp only [hqe, true_or, true_and, ↓reduceIte]; exact hev db1 9 0 rfl rfl
       · simp only [hqe, false_or, ↓reduceIte, ← Bool.and_eq_true]
         exact hev (fun g => pb g && db1 g) 5 0 rfl rfl
     have c3 : ((sSt n).filter (SDk n)).card = if q % 2 = 0 then 25 else 15 := by
       rw [bY _ cC, dW]; simp_rw [cS, hpb, fP, hd2]
       by_cases hqe : q % 2 = 0
       · simp only [hqe, true_or, true_and, ↓reduceIte]; exact hev db2 5 0 rfl rfl
       · simp only [hqe, false_or, ↓reduceIte, ← Bool.and_eq_true]
         exact hev (fun g => pb g && db2 g) 3 0 rfl rfl
     simp only [if_pos h6, hq12, c1, c2, c3, and_self]
   · simp [sSt, h6]
 have bZ : Disjoint (cM n ∪ dSt n) (sSt n) := Finset.disjoint_union_left.mpr ⟨jE, jD⟩
 have mR : (aSp n).card = (cM n).card + (dSt n).card + (sSt n).card := by
   dsimp [aSp]; rw [card_union_of_disjoint bZ, card_union_of_disjoint cU]
 have jZ : ((aSp n).filter (InPentagonDisk n)).card = ((cM n).filter (InPentagonDisk n)).card +
     ((dSt n).filter (InPentagonDisk n)).card +
     ((sSt n).filter (InPentagonDisk n)).card := by
   dsimp [aSp]; rw [Finset.filter_union, card_union_of_disjoint
         (Finset.disjoint_filter_filter bZ),
       Finset.filter_union, card_union_of_disjoint
         (Finset.disjoint_filter_filter cU)]
 have jY : ((aSp n).filter (SDk n)).card = ((cM n).filter (SDk n)).card +
     ((dSt n).filter (SDk n)).card +
     ((sSt n).filter (SDk n)).card := by
   dsimp [aSp]; rw [Finset.filter_union, card_union_of_disjoint
         (Finset.disjoint_filter_filter bZ),
       Finset.filter_union, card_union_of_disjoint
         (Finset.disjoint_filter_filter cU)]
 rw [mR, jZ, jY, nU, kN, kM, b6.1, b6.2.1, b6.2.2, bX.1, bX.2.1, bX.2.2]
 refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩

/-- The `k`-th vertex of the canonical unit-circumradius regular `m`-gon in `ℂ`. -/
noncomputable def regularNGonVertex (m : ℕ) (k : Fin m) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (↑(k : ℕ) : ℂ) / (↑m : ℂ))

/-- A finite set `P : Finset ℂ` is the vertex set of a regular pentagon bounded by the sides and
diagonals of the canonical regular `m`-gon if `P` is the five-point image of a regular pentagon
of positive circumradius `r` and every consecutive edge is contained in a chord joining two
distinct vertices of the regular `m`-gon. -/
def IsBoundedRegularPentagon (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

/-- OEIS A401089 (`n ≥ 1`): the number of regular pentagons bounded by the sides and diagonals of a
regular `5n`-gon. -/
noncomputable def a401089 (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedRegularPentagon (5 * n) P}

/-- The full Euclidean affine line through vertices `i` and `j` of the canonical regular `m`-gon. -/
def regularNGonLine (m : ℕ) (i j : Fin m) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ,
    z = ((1 - t : ℝ) : ℂ) * regularNGonVertex m i + (t : ℂ) * regularNGonVertex m j}

/-- A finite set `P : Finset ℂ` is a regular pentagon formed by the extended side and diagonal
lines of the canonical regular `m`-gon if every consecutive edge lies on the full line joining
two distinct vertices of the regular `m`-gon. -/
def IsExtendedRegularPentagon (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆ regularNGonLine m i j

/-- The number of regular pentagons formed by the extended side and diagonal lines of a regular
`5n`-gon (`n ≥ 1`). -/
noncomputable def extendedPentagonCount (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsExtendedRegularPentagon (5 * n) P}

/-- A finite set `P : Finset ℂ` is the outer vertex set of a regular pentagram `{5/2}` bounded by
the sides and diagonals of the canonical regular `m`-gon if `P` is the five-point image of a
regular pentagon of positive circumradius `r` and every star edge `[v_k,
v_{k+2}]` is contained in a chord joining two distinct vertices of the regular `m`-gon. -/
def IsBoundedRegularPentagram (m : ℕ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 2) % 5)) ⊆
        segment ℝ (regularNGonVertex m i) (regularNGonVertex m j)

/-- The number of regular pentagrams `{5/2}` bounded by the sides and diagonals of a regular
`5n`-gon (`n ≥ 1`). -/
noncomputable def boundedPentagramCount (n : ℕ) : ℕ :=
  Set.ncard {P : Finset ℂ | IsBoundedRegularPentagram (5 * n) P}

/-- Image of a finite set `P : Finset ℂ` under an orientation-preserving (`conjFlag = false`,
`z ↦ a * z + b`) or orientation-reversing (`conjFlag = true`,
`z ↦ a * conj z + b`) Euclidean similarity of `ℂ` (`a ≠ 0`). -/
noncomputable def similarityMap (a b : ℂ) (conjFlag : Bool) (z : ℂ) : ℂ :=
  a * (if conjFlag then starRingEnd ℂ z else z) + b

/-- Regular pentagons bounded by the chords of the image of the canonical regular `m`-gon under any
Euclidean similarity `f`. -/
def IsBoundedRegularPentagonIn (m : ℕ) (f : ℂ → ℂ) (P : Finset ℂ) : Prop :=
  ∃ (c u : ℂ) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
    let v : ℕ → ℂ := fun k =>
      c + (↑r : ℂ) * u * Complex.exp (2 * ↑Real.pi * Complex.I * (↑k : ℂ) / 5)
    (P : Set ℂ) = v '' (Finset.range 5 : Set ℕ) ∧
    ∀ k ∈ Finset.range 5, ∃ i j : Fin m, i ≠ j ∧
      segment ℝ (v k) (v ((k + 1) % 5)) ⊆
        segment ℝ (f (regularNGonVertex m i)) (f (regularNGonVertex m j))
private lemma n9 (m : ℕ) (k : Fin m) :
   regularNGonVertex m k = root m (k.val : ℤ) := by
 simp [regularNGonVertex, root]
private lemma dK {m : ℕ} (hm : 1 ≤ m) (t d : ℕ)
   (hd1 : 1 ≤ d) (hd2 : d ≤ m - 1) (aD : d % 2 = t % 2) :
   let i : Fin m := ⟨((t + 2 * m - d) / 2) % m, mod_lt _ hm⟩
   let j : Fin m := ⟨((t + d) / 2) % m, mod_lt _ hm⟩
   i ≠ j ∧ regularNGonLine m i j = {z : ℂ | (z * cJ (root (2 * m) t)).re = cos (rp * d / m)} ∧
     segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) =
       {z : ℂ | (z * cJ (root (2 * m) t)).re = cos (rp * d / m) ∧ ‖z‖ ≤ 1} := by
 intro i j
 have hda : (i.val : ℤ) + m * (((t + 2 * m - d) / 2) / m : ℕ) = ((t + 2 * m - d) / 2 : ℕ) :=
   by exact_mod_cast mod_add_div ((t + 2 * m - d) / 2) m
 have hdb : (j.val : ℤ) + m * (((t + d) / 2) / m : ℕ) = ((t + d) / 2 : ℕ) :=
   by exact_mod_cast mod_add_div ((t + d) / 2) m
 have h2a : 2 * (((t + 2 * m - d) / 2 : ℕ) : ℤ) = (t : ℤ) + 2 * m - d := by omega
 have h2b : 2 * (((t + d) / 2 : ℕ) : ℤ) = (t : ℤ) + d := by omega
 have hij : i ≠ j := fun h => by
   rw [congr_arg Fin.val h] at hda
   have hd : (m : ℤ) ∣ d := ⟨1 + ((t + d) / 2 / m : ℕ) - ((t + 2 * m - d) / 2 / m : ℕ),
     by linarith⟩
   exact Nat.not_dvd_of_pos_of_lt hd1 (by omega) (Int.ofNat_dvd.mp hd)
 set u := root (2 * m) (t : ℤ); set θ := rp * (d : ℝ) / m
 have hsin : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi (by positivity)
   ((div_lt_iff₀ (Nat.cast_pos.mpr hm)).mpr (by
     exact mul_lt_mul_of_pos_left (by exact_mod_cast (show d < m by omega)) pi_pos))
 have dJ : cJ u ≠ 0 := by rw [r_cj]; exact r_n0 _ _
 have hve : ∀ (k : Fin m) (ε : ℤ), (ε = -1 ∨ ε = 1) → (2 * (m : ℤ)) ∣ 2 * k.val - t - ε * d →
     regularNGonVertex m k * cJ u = ((cos θ : ℝ) : ℂ) + (ε : ℂ) * ((sin θ : ℝ) : ℂ) * I :=
   fun k ε hε hdv => by
     have hr : regularNGonVertex m k * cJ u = root (2 * m) (ε * d) := by
       rw [n9, r_cj, show root m (k.val : ℤ) = root (2 * m) (2 * k.val) by
         simpa [mul_comm] using (r_mr (by norm_num : 2 ≠ 0) m k.val).symm, ← r_ad]
       refine (rt_e (by omega : 0 < 2 * m) _ _).mpr ?_
       rw [Nat.cast_mul, cast_ofNat,
         show (2 : ℤ) * k.val + -↑t - ε * d = 2 * k.val - t - ε * d by ring1]
       exact hdv
     have hθe : 2 * rp * (d : ℝ) / ((2 * m : ℕ) : ℝ) = θ := by
       have : (m : ℝ) ≠ 0 := by positivity
       dsimp [θ]; push_cast; field_simp
     have ⟨h1, h2⟩ := k7 (by omega : 0 < 2 * m) (ε * d); rw [hr]; rcases hε with rfl|rfl
     all_goals simp only [one_mul, neg_one_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul,
       cast_ofNat] at h1 h2 hθe ⊢
     · refine Complex.ext ?_ ?_
       · simp [h1, ← hθe, neg_div, cos_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]
       · simp [h2, ← hθe, mul_neg, neg_mul, neg_div, sin_neg, -Complex.ofReal_cos,
           -Complex.ofReal_sin]
     · refine Complex.ext ?_ ?_
       · simp [h1, ← hθe, -Complex.ofReal_cos, -Complex.ofReal_sin]
       · simp [h2, ← hθe, -Complex.ofReal_cos, -Complex.ofReal_sin]
 have hri := hve i (-1) (Or.inl rfl) ⟨1 - ((t + 2 * m - d) / 2 / m : ℕ), by linarith⟩
 have hrj := hve j 1 (Or.inr rfl) ⟨-((t + d) / 2 / m : ℕ), by linarith⟩
 have dO : ∀ s : ℝ, (((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j) *
     cJ u = ((cos θ : ℝ) : ℂ) + (((2 * s - 1) * sin θ : ℝ) : ℂ) * I :=
   fun s => by rw [add_mul, mul_assoc, mul_assoc, hri, hrj]; push_cast; ring1
 have kY : regularNGonLine m i j = {z : ℂ | (z * cJ u).re = cos θ} := by
   ext z; refine ⟨fun ⟨s, hs⟩ => by
     dsimp; rw [hs, dO]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin], fun hre => ?_⟩
   refine ⟨((z * cJ u).im / sin θ + 1) / 2, mul_right_cancel₀ dJ ?_⟩
   rw [dO, show (2 * (((z * cJ u).im / sin θ + 1) / 2) - 1) * sin θ =
     (z * cJ u).im by have := hsin.ne'; field_simp; ring1]
   have hre' : (z * cJ u).re = cos θ := hre
   apply Complex.ext <;> simp [hre', -Complex.ofReal_cos, -Complex.ofReal_sin]
 refine ⟨hij, kY, Set.ext fun z => ?_⟩
 have hsq : ∀ s : ℝ,
   ‖(((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j)‖ ≤ 1 ↔
     0 ≤ s ∧ s ≤ 1 := fun s => by
   have hn : ‖(((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j)‖ ^ 2 =
       cos θ ^ 2 + ((2 * s - 1) * sin θ) ^ 2 := by
     rw [show ‖(((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j)‖ =
       ‖(((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j) * cJ u‖
       by rw [norm_mul, r_cj, r_nm, mul_one], dO, Complex.sq_norm,
       normSq_apply]; simp [sq, -Complex.ofReal_cos, -Complex.ofReal_sin]
   have hcs := Real.sin_sq_add_cos_sq θ
   refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => by
     have : (2 * s - 1) ^ 2 ≤ 1 := by
       have : (2 * s - 1) ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr
         (by rw [abs_one, abs_le]; exact ⟨by linarith, by linarith⟩)
       linarith
     exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by rw [hn]; linarith [mul_le_of_le_one_left
                                                    (sq_nonneg (sin θ)) this])⟩
   have hn1 : ‖((1 - s : ℝ) : ℂ) * regularNGonVertex m i + s * regularNGonVertex m j‖ ^ 2 ≤ 1 :=
     (sq_le_one_iff₀ (norm_nonneg _)).mpr h
   have : (2 * s - 1) ^ 2 ≤ 1 := le_of_not_gt
     fun hg => by linarith [lt_mul_of_one_lt_left (sq_pos_of_pos hsin) hg]
   have ⟨u0, u1⟩ := abs_le_of_sq_le_sq' (by linarith : (2 * s - 1) ^ 2 ≤ 1 ^ 2) zero_le_one
   exact ⟨by linarith, by linarith⟩
 simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul]
 refine ⟨fun ⟨s, hs, hz⟩ => ⟨by rw [← hz, dO]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin],
                                 hz ▸ (hsq s).mpr hs⟩, fun ⟨hre, hn⟩ => ?_⟩
 obtain ⟨s, rfl⟩ := (Set.ext_iff.mp kY z).mpr hre; exact ⟨s, (hsq s).mp hn, rfl⟩
private lemma chord_support_eq {m : ℕ} (hm : 1 ≤ m) (t d : ℕ)
   (hd1 : 1 ≤ d) (hd2 : d ≤ m - 1) (aD : d % 2 = t % 2) :
   ∃ i j : Fin m, i ≠ j ∧ regularNGonLine m i j = {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re =
       cos (rp * (d : ℝ) / (m : ℝ))} ∧
     segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) =
       {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re = cos (rp * (d : ℝ) / (m : ℝ)) ∧ ‖z‖ ≤ 1} :=
 ⟨_, _, dK hm t d hd1 hd2 aD⟩
private lemma g7 {u p q : ℂ} {h : ℝ}
   (hp : (p * cJ u).re = h ∧ ‖p‖ ≤ 1)
   (hq : (q * cJ u).re = h ∧ ‖q‖ ≤ 1) :
   segment ℝ p q ⊆ {z : ℂ | (z * cJ u).re = h ∧ ‖z‖ ≤ 1} := by
 intro z hz; rw [segment_eq_image] at hz; rcases hz with ⟨s, hs0, rfl⟩
 simp only [real_smul]
 refine ⟨by simp only [add_mul, mul_assoc, add_re, re_ofReal_mul, hp.1, hq.1]; ring1, ?_⟩
 calc ‖((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q‖
     ≤ ‖((1 - s : ℝ) : ℂ) * p‖ + ‖(s : ℂ) * q‖ := norm_add_le _ _
   _ = |1 - s| * ‖p‖ + |s| * ‖q‖ := by simp only [norm_mul, norm_real, Real.norm_eq_abs]
   _ ≤ (1 - s) * 1 + s * 1 := by
       rw [abs_of_nonneg (by linarith [hs0.2]), abs_of_nonneg hs0.1]
       exact add_le_add (mul_le_mul_of_nonneg_left hp.2 (by linarith [hs0.2]))
         (mul_le_mul_of_nonneg_left hq.2 hs0.1)
   _ = 1 := by ring1
private lemma chord_to_support {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
   ∃ t < 2 * m, ∃ d : ℕ, 1 ≤ d ∧ d ≤ m - 1 ∧ d % 2 = t % 2 ∧
     regularNGonLine m i j = {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re =
       cos (rp * (d : ℝ) / (m : ℝ))} ∧
     segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) =
       {z : ℂ | (z * cJ (root (2 * m) (t : ℤ))).re = cos (rp * (d : ℝ) / (m : ℝ)) ∧ ‖z‖ ≤ 1} := by
 have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
 wlog hlt : i < j generalizing i j
 · obtain ⟨t, ht, d, d1, d2, dp, hl, hs⟩ := this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
   refine ⟨t, ht, d, d1, d2, dp, ?_, by rwa [segment_symm]⟩
   rw [← hl]; ext z; exact ⟨fun ⟨s, h⟩ => ⟨1 - s, by rw [h]; push_cast; ring1⟩,
     fun ⟨s, h⟩ => ⟨1 - s, by rw [h]; push_cast; ring1⟩⟩
 have := i.isLt; have := j.isLt; have : i.val < j.val := hlt
 have hsp := dK hm (i.val + j.val) (j.val - i.val) (by omega) (by omega) (by omega)
 have hi : (⟨((i.val + j.val + 2 * m - (j.val - i.val)) / 2) % m,
     mod_lt _ hm⟩ : Fin m) = i := Fin.ext (by
   dsimp; rw [show (i.val + j.val + 2 * m - (j.val - i.val)) / 2 = i.val + m by omega,
     add_mod_right, mod_eq_of_lt i.isLt])
 have hj : (⟨((i.val + j.val + (j.val - i.val)) / 2) % m, mod_lt _ hm⟩ : Fin m) = j := Fin.ext (by
   dsimp; rw [show (i.val + j.val + (j.val - i.val)) / 2 = j.val by omega,
     mod_eq_of_lt j.isLt])
 dsimp only at hsp; rw [hi, hj] at hsp
 exact ⟨i.val + j.val, by omega, j.val - i.val, by omega, by omega, by omega, hsp.2.1, hsp.2.2⟩
private lemma unit_normal_unique {p q u₁ u₂ : ℂ} {h₁ h₂ : ℝ} (hpq : p ≠ q)
   (hu₁ : ‖u₁‖ = 1) (hu2 : ‖u₂‖ = 1)
   (hp₁ : (p * cJ u₁).re = h₁) (hq₁ : (q * cJ u₁).re = h₁)
   (hp₂ : (p * cJ u₂).re = h₂) (hq₂ : (q * cJ u₂).re = h₂) :
   (u₁ = u₂ ∧ h₁ = h₂) ∨ (u₁ = -u₂ ∧ h₁ = -h₂) := by
 set δ := p - q; have hδ : δ ≠ 0 := sub_ne_zero.mpr hpq
 have hr1 : (δ * cJ u₁).re = 0 := by simp [δ, sub_mul, hp₁, hq₁]
 have hr2 : (δ * cJ u₂).re = 0 := by simp [δ, sub_mul, hp₂, hq₂]
 set w := (δ * cJ u₂) / (δ * cJ u₁); have hu₁0 : cJ u₁ ≠ 0 := by
   intro h; have := congr_arg norm h; simp [hu₁] at this
 have fX : w = cJ u₂ / cJ u₁ := mul_div_mul_left _ _ hδ; have fW : w.im = 0 := by
   set a := δ * cJ u₂; set b := δ * cJ u₁
   have hb0 : b.im ≠ 0 := fun h => mul_ne_zero hδ hu₁0 (Complex.ext hr1 h)
   have hab : a = (a.im : ℂ) * I := Complex.ext (by simp [hr2]) (by simp)
   have hbb : b = (b.im : ℂ) * I := Complex.ext (by simp [hr1]) (by simp); change (a / b).im = 0
   rw [hab, hbb, mul_div_mul_right _ _ I_ne_zero,
     show ((a.im : ℂ) / (b.im : ℂ)) = ((a.im / b.im : ℝ) : ℂ) by push_cast; rfl]
   exact ofReal_im _
 have jW : ‖w‖ = 1 := by rw [fX, norm_div, norm_conj, norm_conj, hu2, hu₁, div_one]
 have mN : w.re ^ 2 = 1 := by
   have := Complex.sq_norm w; rw [jW, one_pow, normSq_apply, fW] at this; linarith
 have hw_pm : w = 1 ∨ w = -1 := by
   rcases sq_eq_one_iff.mp mN with h|h
   · left; exact Complex.ext (by simp [h]) (by simp [fW])
   · right; exact Complex.ext (by simp [h]) (by simp [fW])
 rcases hw_pm with h|h
 · left
   have hc : cJ u₂ = cJ u₁ := (div_eq_one_iff_eq hu₁0).mp (fX.symm.trans h)
   have hu : u₁ = u₂ := (cJ).injective hc.symm; exact ⟨hu, by rw [← hp₁, ← hp₂, hu]⟩
 · right
   have hc : cJ u₂ = -cJ u₁ := by
     have := (div_eq_iff hu₁0).mp (fX.symm.trans h); linear_combination this
   have hu : u₁ = -u₂ := (cJ).injective (by rw [map_neg, hc, neg_neg])
   exact ⟨hu, by rw [← hp₁, hu, map_neg, mul_neg, Complex.neg_re, hp₂]⟩
private lemma regular_edge_normal (c u : ℂ) (r : ℝ) (hr : 0 < r) (hu : ‖u‖ = 1) (k : ℕ) :
   let v : ℕ → ℂ := fun j => c + (r : ℂ) * u * root 5 (j : ℤ)
   let n₁ := u * root 10 (2 * (k : ℤ) + 1)
   let n₂ := u * root 10 (2 * (k : ℤ) + 2)
   (v k ≠ v ((k + 1) % 5) ∧ ‖n₁‖ = 1 ∧ (v k * cJ n₁).re = r * cos (rp / 5) + (c * cJ n₁).re ∧
     (v ((k + 1) % 5) * cJ n₁).re = r * cos (rp / 5) + (c * cJ n₁).re) ∧
   (v k ≠ v ((k + 2) % 5) ∧ ‖n₂‖ = 1 ∧ (v k * cJ n₂).re = r * cos (2 * rp / 5) + (c * cJ n₂).re ∧
     (v ((k + 2) % 5) * cJ n₂).re = r * cos (2 * rp / 5) + (c * cJ n₂).re) := by
 intro v n₁ n₂
 have gT : ∀ a : ℕ, root 5 ((a % 5 : ℕ) : ℤ) = root 5 (a : ℤ) := fun a =>
   (rt_e (by norm_num) _ _).mpr ⟨-(a / 5 : ℤ), by omega⟩
 have dJ : u ≠ 0 := fun h => by simp [h] at hu
 have hucu : u * cJ u = 1 := by
   rw [mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
 have nA : ∀ a : ℤ, root 5 a = root 10 (2 * a) := fun a => by
   simpa [mul_comm] using (r_mr (by norm_num : 2 ≠ 0) 5 a).symm
 have fK : ∀ (a b : ℤ), ((c + (r : ℂ) * u * root 5 a) * cJ (u * root 10 b)).re =
     r * cos (rp * ((2 * a - b : ℤ) : ℝ) / 5) + (c * cJ (u * root 10 b)).re := fun a b => by
   have d8 : (r : ℂ) * u * root 5 a * cJ (u * root 10 b) = (r : ℂ) * root 10 (2 * a - b) := by
     rw [map_mul, r_cj, nA]
     calc (r : ℂ) * u * root 10 (2 * a) * (cJ u * root 10 (-b))
         = (r : ℂ) * (u * cJ u) * (root 10 (2 * a) * root 10 (-b)) := by ring1
       _ = (r : ℂ) * root 10 (2 * a - b) := by rw [hucu, mul_one, ← r_ad, sub_eq_add_neg]
   rw [add_mul, add_re, d8, re_ofReal_mul, (k7 (by norm_num) _).1, add_comm]
   congr 3; push_cast; ring1
 have d9 : ∀ s : ℕ, s = 1 ∨ s = 2 → v k ≠ v ((k + s) % 5) := fun s hs h => by
   dsimp only [v] at h; rw [gT (k + s)] at h
   have h1 : (r : ℂ) * u * root 5 (k : ℤ) = (r : ℂ) * u * root 5 ((k + s : ℕ) : ℤ) :=
     add_left_cancel h
   have h2 := mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') dJ) h1
   rcases (rt_e (by norm_num) _ _).mp h2 with ⟨q, hq⟩
   rcases hs with rfl|rfl <;> omega
 refine ⟨⟨d9 1 (Or.inl rfl), by rw [norm_mul, hu, r_nm, one_mul], ?_, ?_⟩,
   ⟨d9 2 (Or.inr rfl), by rw [norm_mul, hu, r_nm, one_mul], ?_, ?_⟩⟩
 · rw [fK, show (2 * (k : ℤ) - (2 * k + 1) : ℤ) = -1 by ring1]
   push_cast; rw [mul_neg_one, neg_div, cos_neg]
 · dsimp only [v]; rw [gT (k + 1), fK,
     show (2 * ((k + 1 : ℕ) : ℤ) - (2 * k + 1) : ℤ) = 1 by push_cast; ring1]
   push_cast; rw [mul_one]
 · rw [fK, show (2 * (k : ℤ) - (2 * k + 2) : ℤ) = -2 by ring1]
   rw [show rp * ((-2 : ℤ) : ℝ) / 5 = -(2 * rp / 5) by push_cast; ring1, cos_neg]
 · dsimp only [v]; rw [gT (k + 2), fK,
     show (2 * ((k + 2 : ℕ) : ℤ) - (2 * k + 2) : ℤ) = 2 by push_cast; ring1]
   congr 3; push_cast; ring1

/-- **Theorem 2 (Divisibility Obstruction for Regular Pentagons and Pentagrams).** If `5 ∤ m`,
no regular pentagon or regular pentagram is bounded by the sides and diagonals of a regular
`m`-gon, and no regular pentagon is formed by its extended side and diagonal lines. -/
theorem boundedRegularPentagon_empty_of_not_dvd {m : ℕ} (h5 : ¬ 5 ∣ m) (P : Finset ℂ) :
    ¬ IsBoundedRegularPentagon m P ∧
    ¬ IsExtendedRegularPentagon m P ∧
    ¬ IsBoundedRegularPentagram m P := by
  have c9 : ∀ i j : Fin m,
      segment ℝ (regularNGonVertex m i) (regularNGonVertex m j) ⊆ regularNGonLine m i j := by
    intro i j z hz
    simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul] at hz
    rcases hz with ⟨s, _, rfl⟩; exact ⟨s, by push_cast; rfl⟩
  have dH : ¬ IsExtendedRegularPentagon m P := by
    rintro ⟨c, u, r, hr, hu, _, hedges⟩
    obtain ⟨i0, j0, hij0, hs₀⟩ := hedges 0 (by norm_num)
    obtain ⟨i₁, j1, hij1, hs₁⟩ := hedges 1 (by norm_num)
    have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact h5 ⟨0, rfl⟩
    obtain ⟨t0, _, d₀, _, _, _, hl0, _⟩ := chord_to_support hij0
    obtain ⟨t₁, _, d₁, _, _, _, hl₁, _⟩ := chord_to_support hij1; rw [hl0] at hs₀; rw [hl₁] at hs₁
    have hv : ∀ k : ℕ, exp (2 * ↑rp * I * (k : ℂ) / 5) = root 5 (k : ℤ) := fun k => by simp [root]
    simp_rw [hv] at hs₀ hs₁; obtain ⟨e0, _⟩ := regular_edge_normal c u r hr hu 0
    obtain ⟨e1, _⟩ := regular_edge_normal c u r hr hu 1
    have u0 := unit_normal_unique e0.1 e0.2.1 (r_nm _ _) e0.2.2.1 e0.2.2.2
      (hs₀ (left_mem_segment _ _ _)) (hs₀ (right_mem_segment _ _ _))
    have u1 := unit_normal_unique e1.1 e1.2.1 (r_nm _ _) e1.2.2.1 e1.2.2.2
      (hs₁ (left_mem_segment _ _ _)) (hs₁ (right_mem_segment _ _ _))
    have mU : (u * root 10 1) ^ 2 = root m (t0 : ℤ) := by
      have h : (root (2 * m) (t0 : ℤ)) ^ 2 = root m (t0 : ℤ) := by
        rw [r_pw, mul_comm (t0 : ℤ) ((2 : ℕ) : ℤ)]; exact rml (by norm_num : 2 ≠ 0) m (t0 : ℤ)
      rcases u0 with ⟨e, _⟩|⟨e, _⟩
      · rw [show u * root 10 (2 * ((0 : ℕ) : ℤ) + 1) = u * root 10 1 by norm_num] at e
        rw [e]; exact h
      · rw [show u * root 10 (2 * ((0 : ℕ) : ℤ) + 1) = u * root 10 1 by norm_num] at e
        rw [e, neg_sq]; exact h
    have mT : (u * root 10 3) ^ 2 = root m (t₁ : ℤ) := by
      have h : (root (2 * m) (t₁ : ℤ)) ^ 2 = root m (t₁ : ℤ) := by
        rw [r_pw, mul_comm (t₁ : ℤ) ((2 : ℕ) : ℤ)]; exact rml (by norm_num : 2 ≠ 0) m (t₁ : ℤ)
      rcases u1 with ⟨e, _⟩|⟨e, _⟩
      · rw [show u * root 10 (2 * ((1 : ℕ) : ℤ) + 1) = u * root 10 3 by norm_num] at e
        rw [e]; exact h
      · rw [show u * root 10 (2 * ((1 : ℕ) : ℤ) + 1) = u * root 10 3 by norm_num] at e
        rw [e, neg_sq]; exact h
    have gK : root 5 2 = root m ((t₁ : ℤ) - (t0 : ℤ)) := by
      have dJ : u ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by simp [h] at hu)
      have eM : (u * root 10 3) ^ 2 / (u * root 10 1) ^ 2 = root 5 2 := by
        rw [mul_pow, mul_pow, mul_div_mul_left _ _ dJ, r_pw, r_pw, ← r_sb]
        norm_num; simpa using rml (by norm_num : 2 ≠ 0) 5 2
      rw [← eM, mT, mU, ← r_sb]
    have h1 := (r_mr (by omega : m ≠ 0) 5 2).symm
    have h2 := (rml (by norm_num : 5 ≠ 0) m ((t₁ : ℤ) - (t0 : ℤ))).symm
    rw [h1, h2, mul_comm 5 m] at gK; rcases (rt_e (by omega) _ _).mp gK with ⟨q, hq⟩
    have c8 : (5 : ℤ) ∣ 2 * (m : ℤ) := ⟨q * m + (t₁ - t0), by push_cast at hq; linarith⟩
    rcases c8 with ⟨w, hw⟩; exact h5 (by omega)
  refine ⟨fun ⟨c, u, r, hr, hu, hP, he⟩ => dH ⟨c, u, r, hr, hu, hP, fun k hk =>
    let ⟨i, j, hij, hs⟩ := he k hk; ⟨i, j, hij, hs.trans (c9 i j)⟩⟩,
    dH, ?_⟩
  rintro ⟨c, u, r, hr, hu, _, hedges⟩
  obtain ⟨i0, j0, hij0, hs₀⟩ := hedges 0 (by norm_num)
  obtain ⟨i₁, j1, hij1, hs₁⟩ := hedges 1 (by norm_num)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact h5 ⟨0, rfl⟩
  obtain ⟨t0, _, d₀, _, _, _, _, hseg0⟩ := chord_to_support hij0
  obtain ⟨t₁, _, d₁, _, _, _, _, hseg1⟩ := chord_to_support hij1
  rw [hseg0] at hs₀; rw [hseg1] at hs₁
  have hv : ∀ k : ℕ, exp (2 * ↑rp * I * (k : ℂ) / 5) = root 5 (k : ℤ) := fun k => by simp [root]
  simp_rw [hv] at hs₀ hs₁; obtain ⟨_, e0⟩ := regular_edge_normal c u r hr hu 0
  obtain ⟨_, e1⟩ := regular_edge_normal c u r hr hu 1
  have u0 := unit_normal_unique e0.1 e0.2.1 (r_nm _ _) e0.2.2.1 e0.2.2.2
    (hs₀ (left_mem_segment _ _ _)).1 (hs₀ (right_mem_segment _ _ _)).1
  have u1 := unit_normal_unique e1.1 e1.2.1 (r_nm _ _) e1.2.2.1 e1.2.2.2
    (hs₁ (left_mem_segment _ _ _)).1 (hs₁ (right_mem_segment _ _ _)).1
  have mU : (u * root 10 2) ^ 2 = root m (t0 : ℤ) := by
    have h : (root (2 * m) (t0 : ℤ)) ^ 2 = root m (t0 : ℤ) := by
      rw [r_pw, mul_comm (t0 : ℤ) ((2 : ℕ) : ℤ)]; exact rml (by norm_num : 2 ≠ 0) m (t0 : ℤ)
    rcases u0 with ⟨e, _⟩|⟨e, _⟩ <;> (norm_num at e; rw [e]; simp [h])
  have mT : (u * root 10 4) ^ 2 = root m (t₁ : ℤ) := by
    have h : (root (2 * m) (t₁ : ℤ)) ^ 2 = root m (t₁ : ℤ) := by
      rw [r_pw, mul_comm (t₁ : ℤ) ((2 : ℕ) : ℤ)]; exact rml (by norm_num : 2 ≠ 0) m (t₁ : ℤ)
    rcases u1 with ⟨e, _⟩|⟨e, _⟩ <;> (norm_num at e; rw [e]; simp [h])
  have gK : root 5 2 = root m ((t₁ : ℤ) - (t0 : ℤ)) := by
    have dJ : u ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by simp [h] at hu)
    have eM : (u * root 10 4) ^ 2 / (u * root 10 2) ^ 2 = root 5 2 := by
      rw [mul_pow, mul_pow, mul_div_mul_left _ _ dJ, r_pw, r_pw, ← r_sb]
      norm_num; simpa using rml (by norm_num : 2 ≠ 0) 5 2
    rw [← eM, mT, mU, ← r_sb]
  have h1 := (r_mr (by omega : m ≠ 0) 5 2).symm
  have h2 := (rml (by norm_num : 5 ≠ 0) m ((t₁ : ℤ) - (t0 : ℤ))).symm
  rw [h1, h2, mul_comm 5 m] at gK; rcases (rt_e (by omega) _ _).mp gK with ⟨q, hq⟩
  have c8 : (5 : ℤ) ∣ 2 * (m : ℤ) := ⟨q * m + (t₁ - t0), by push_cast at hq; linarith⟩
  rcases c8 with ⟨w, hw⟩; exact h5 (by omega)
private lemma support_vertex_norm_le_one_iff {n c d₁ d₂ : ℕ} (hn : 1 ≤ n)
   (hc : c = 1 ∨ c = 2) (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ 5 * n - 1) (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ 5 * n - 1)
   {w u : ℂ} (hu : ‖u‖ = 1)
   (hw₁ : (w * cJ u).re = cos (rp * (d₁ : ℝ) / (5 * (n : ℝ))))
   (hw₂ : (w * cJ (u * root 5 (c : ℤ))).re = cos (rp * (d₂ : ℝ) / (5 * (n : ℝ)))) :
   ‖w‖ ≤ 1 ↔ 2 * c * n ≤ d₁ + d₂ ∧ d₁ ≤ d₂ + 2 * c * n ∧
     d₂ ≤ d₁ + 2 * c * n ∧ d₁ + d₂ ≤ (10 - 2 * c) * n := by
 set z := w * cJ u; set θ₁ := rp * (d₁ : ℝ) / (5 * (n : ℝ))
 set θ₂ := rp * (d₂ : ℝ) / (5 * (n : ℝ)); set α := 2 * rp * (c : ℝ) / 5
 have hα_pos : 0 < α ∧ α < rp := by
   rcases hc with rfl|rfl <;> (dsimp [α]; push_cast; constructor <;> linarith [pi_pos])
 have eE : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos.1 hα_pos.2
 have hz_re : z.re = cos θ₁ := hw₁; have mK : z.re * cos α + z.im * sin α = cos θ₂ := by
   have : w * cJ (u * root 5 (c : ℤ)) = z * root 5 (-(c : ℤ)) := by
     dsimp [z]; rw [map_mul, r_cj]; ring1
   rw [this, mul_re, (k7 (by norm_num) _).1, (k7 (by norm_num) _).2] at hw₂
   simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, cos_neg, sin_neg,
     mul_neg, sub_neg_eq_add] at hw₂
   exact hw₂
 have hfact : (z.re ^ 2 + z.im ^ 2 - 1) * sin α ^ 2 =
     (cos θ₂ - cos (θ₁ - α)) * (cos θ₂ - cos (θ₁ + α)) := by
   rw [cos_sub, cos_add, ← mK, hz_re]; linear_combination sin α ^ 2 * Real.sin_sq_add_cos_sq θ₁
 have fS : ‖w‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
   have hnz : ‖z‖ = ‖w‖ := by dsimp [z]; rw [norm_mul, norm_conj, hu, mul_one]
   have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
     rw [Complex.sq_norm, normSq_apply]; ring1
   rw [← hnz, ← hsq]; exact (sq_le_one_iff₀ (norm_nonneg z)).symm
 have hθ₂_mem : θ₂ ∈ Set.Icc 0 rp := by
   refine ⟨by positivity, ?_⟩
   dsimp [θ₂]; rw [div_le_iff₀ (by positivity)]
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show d₂ ≤ 5 * n by omega)) pi_pos.le
 have hα_eq : α = rp * ((2 * c * n : ℕ) : ℝ) / (5 * (n : ℝ)) := by
   have hn' : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega); dsimp [α]; push_cast; field_simp
 have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
 have hθ₁_bd : 0 < θ₁ ∧ θ₁ < rp := ⟨by dsimp [θ₁]; positivity, by
   dsimp [θ₁]; rw [div_lt_iff₀ (by positivity)]
   exact mul_lt_mul_of_pos_left (by exact_mod_cast (show d₁ < 5 * n by omega)) pi_pos⟩
 have h1 : cos θ₂ ≤ cos (θ₁ - α) ↔ 2 * c * n ≤ d₁ + d₂ ∧ d₁ ≤ d₂ + 2 * c * n := by
   set φ := |θ₁ - α|
   have jH : cos (θ₁ - α) = cos φ := by
     dsimp [φ]; rcases le_or_gt 0 (θ₁ - α) with h|h
     · rw [abs_of_nonneg h]
     · rw [abs_of_neg h, cos_neg]
   have hφ_mem : φ ∈ Set.Icc 0 rp := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ₁_bd.1, hα_pos.2],
       by linarith [hθ₁_bd.2, hα_pos.1]⟩⟩
   rw [jH, strictAntiOn_cos.le_iff_ge hθ₂_mem hφ_mem]; dsimp [φ, θ₁, θ₂]
   rw [hα_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * n),
     div_le_div_iff_of_pos_right (by positivity), ← mul_sub, abs_mul,
     abs_of_pos pi_pos, mul_le_mul_iff_right₀ pi_pos, abs_le]
   have nO : (-(d₂ : ℝ) ≤ (d₁ : ℝ) - ((2 * c * n : ℕ) : ℝ)) ↔ 2 * c * n ≤ d₁ + d₂ :=
     ⟨fun h => by exact_mod_cast (show ((2 * c * n : ℕ) : ℝ) ≤ ((d₁ +
                   d₂ : ℕ) : ℝ) by push_cast at h ⊢; linarith),
      fun h => by have h' : ((2 * c * n : ℕ) : ℝ) ≤ ((d₁ + d₂ : ℕ) : ℝ) := by exact_mod_cast h
                  push_cast at h' ⊢; linarith⟩
   have gV : ((d₁ : ℝ) - ((2 * c * n : ℕ) : ℝ) ≤ (d₂ : ℝ)) ↔ d₁ ≤ d₂ + 2 * c * n :=
     ⟨fun h => by exact_mod_cast (show (d₁ : ℝ) ≤ ((d₂ + 2 * c *
                   n : ℕ) : ℝ) by push_cast at h ⊢; linarith),
      fun h => by have h' : (d₁ : ℝ) ≤ ((d₂ + 2 * c * n : ℕ) : ℝ) := by exact_mod_cast h
                  push_cast at h' ⊢; linarith⟩
   rw [nO, gV]
 have h2 : cos (θ₁ + α) ≤ cos θ₂ ↔ d₂ ≤ d₁ + 2 * c * n ∧ d₁ + d₂ ≤ (10 - 2 * c) * n := by
   set ψ := if θ₁ + α ≤ rp then θ₁ + α else 2 * rp - (θ₁ + α)
   have hcos_ψ : cos (θ₁ + α) = cos ψ := by
     dsimp [ψ]; split_ifs with h
     · rfl
     · exact (cos_two_pi_sub _).symm
   have hψ_mem : ψ ∈ Set.Icc 0 rp := by
     dsimp [ψ]; split_ifs with h <;> constructor <;>
       linarith [hθ₁_bd.1, hθ₁_bd.2, hα_pos.1, hα_pos.2]
   have hboth : θ₂ ≤ ψ ↔ θ₂ ≤ θ₁ + α ∧ θ₁ + α + θ₂ ≤ 2 * rp := by
     dsimp [ψ]; split_ifs with h
     · exact ⟨fun hle => ⟨hle, by linarith [hθ₂_mem.2]⟩, fun hle => hle.1⟩
     · exact ⟨fun hle => ⟨by linarith [hθ₂_mem.2], by linarith⟩, fun hle => by linarith⟩
   rw [hcos_ψ, strictAntiOn_cos.le_iff_ge hψ_mem hθ₂_mem, hboth]
   have ha : θ₂ ≤ θ₁ + α ↔ d₂ ≤ d₁ + 2 * c * n := by
     dsimp [θ₁, θ₂]; rw [hα_eq, ← add_div, div_le_div_iff_of_pos_right (by positivity),
       ← mul_add, mul_le_mul_iff_right₀ pi_pos]
     have : (d₂ : ℝ) ≤ ((d₁ + 2 * c * n : ℕ) : ℝ) ↔ d₂ ≤ d₁ + 2 * c * n := by
       exact_mod_cast Iff.rfl
     simpa [Nat.cast_add] using this
   have hb : θ₁ + α + θ₂ ≤ 2 * rp ↔ d₁ + d₂ ≤ (10 - 2 * c) * n := by
     dsimp [θ₁, θ₂]; rw [hα_eq, ← add_div, ← add_div, div_le_iff₀ (by positivity)]
     have hpi : rp * (d₁ : ℝ) + rp * ↑(2 * c * n) + rp * (d₂ : ℝ) ≤
         2 * rp * (5 * (n : ℝ)) ↔
         ((d₁ + 2 * c * n + d₂ : ℕ) : ℝ) ≤ ((10 * n : ℕ) : ℝ) := by
       push_cast; exact ⟨fun h => le_of_mul_le_mul_left (show rp * ((d₁ : ℝ) + 2 * c * n +
         d₂) ≤ rp * (10 * n) by linarith) pi_pos,
         fun h => by linarith [mul_le_mul_of_nonneg_left h pi_pos.le]⟩
     rw [hpi, Nat.cast_le]; rcases hc with rfl|rfl <;> omega
   rw [ha, hb]
 have kF : cos (θ₁ + α) ≤ cos (θ₁ - α) := by
   have hdif : cos (θ₁ - α) - cos (θ₁ + α) = 2 * sin θ₁ * sin α := by
     rw [cos_sub, cos_add]; ring1
   linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ₁_bd.1 hθ₁_bd.2) eE]
 have gM : (cos θ₂ - cos (θ₁ - α)) * (cos θ₂ - cos (θ₁ + α)) ≤ 0 ↔
     cos θ₂ ≤ cos (θ₁ - α) ∧ cos (θ₁ + α) ≤ cos θ₂ := by
   refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
   by_cases ha : cos θ₂ ≤ cos (θ₁ - α)
   · refine ⟨ha, ?_⟩
     rcases eq_or_lt_of_le ha with he|hlt
     · linarith
     · exact le_of_not_gt fun hg => by
         linarith [mul_pos_of_neg_of_neg (show cos θ₂ - cos (θ₁ -
         α) < 0 by linarith) (show cos θ₂ - cos (θ₁ + α) < 0 by linarith)]
   · exact (not_le_of_gt (mul_pos (by linarith) (by linarith)) h).elim
 rw [fS, show (z.re ^ 2 + z.im ^ 2 ≤ 1) ↔ (z.re ^ 2 + z.im ^ 2 - 1) * sin α ^ 2 ≤ 0 from
   ⟨fun h => mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _),
    fun h => by linarith [nonpos_of_mul_nonpos_left h (sq_pos_of_pos eE)]⟩,
   hfact, gM, h1, h2, and_assoc]
private noncomputable def pNml (n t0 : ℕ) (j : Fin 5) : ℂ :=
 root (10 * n) ((t0 : ℤ) + 2 * (n : ℤ) * (j.val : ℤ))
private noncomputable def pOfs (n : ℕ) (d : Fin 5 → ℕ) (j : Fin 5) : ℝ :=
 cos (rp * (d j : ℝ) / (5 * (n : ℝ)))
private noncomputable def pCnt (n t0 : ℕ) (d : Fin 5 → ℕ) : ℂ :=
 ((2 / 5 : ℝ) : ℂ) * ∑ j : Fin 5, (pOfs n d j : ℂ) * pNml n t0 j
private noncomputable def pIr (n : ℕ) (d : Fin 5 → ℕ) : ℝ :=
 (1 / 5 : ℝ) * ∑ j : Fin 5, pOfs n d j
private noncomputable def pFst (n step : ℕ) (p : Fin (2 * n) × (Fin 5 → ℕ)) :
   Finset ℂ :=
 let c := pCnt n p.1.val p.2
 let r := pIr n p.2 / cos ((step : ℝ) * rp / 5)
 let u := pNml n p.1.val 0 * root 10 (-(step : ℤ))
 (range 5).image (fun k : ℕ => c + (r : ℂ) * u * root 5 (k : ℤ))
private lemma hR (n t0 : ℕ) (hn : 1 ≤ n) (j : Fin 5) :
   pNml n t0 j = pNml n t0 0 * root 5 (j.val : ℤ) := by
 dsimp [pNml]; have hr5 : root 5 (j.val : ℤ) = root (10 * n) (2 * (n : ℤ) * (j.val : ℤ)) := by
   rw [show 10 * n = (2 * n) * 5 by ring1,
     show 2 * (n : ℤ) * (j.val : ℤ) = ((2 * n : ℕ) : ℤ) * (j.val : ℤ) by push_cast; ring1]
   exact (rml (by omega : 2 * n ≠ 0) 5 _).symm
 rw [hr5, ← r_ad]; simp
private lemma mkPent_fourier_inv {n : ℕ} (hn : 1 ≤ n) (t0 : ℕ) {d : Fin 5 → ℕ}
   (bC : IsSupportTuple n d) (k : Fin 5) :
   pIr n d + (pCnt n t0 d * cJ (pNml n t0 k)).re = pOfs n d k := by
 have jU : ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (2 * (j.val : ℤ)) = 0 := by
   have hs := bC.2.1; simp_rw [j9 hn] at hs; have aP : (2 : ℂ) * ∑ j : Fin 5,
       (pOfs n d j : ℂ) * root 5 (2 * (j.val : ℤ)) = 0 := by
     rw [mul_sum]; rw [← hs]; refine sum_congr rfl fun j _ => ?_
     dsimp [pOfs]; push_cast; ring1
   exact (mul_eq_zero.mp aP).resolve_left two_ne_zero
 have kI : ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-(2 * (j.val : ℤ))) = 0 := by
   have := congr_arg (cJ) jU; simp only [map_sum, map_mul, conj_ofReal, r_cj, map_zero] at this
   exact this
 have d8 : pCnt n t0 d * cJ (pNml n t0 k) = ((2 / 5 : ℝ) : ℂ) * ∑ j : Fin 5,
       (pOfs n d j : ℂ) * root 5 ((j.val : ℤ) - (k.val : ℤ)) := by
   dsimp [pCnt]; rw [mul_assoc, sum_mul]; congr 1
   refine sum_congr rfl fun j _ => ?_
   rw [hR n t0 hn j, hR n t0 hn k, map_mul, r_cj]
   have hu1 : pNml n t0 0 * cJ (pNml n t0 0) = 1 := by
     dsimp [pNml]; rw [r_cj, ← r_ad, add_neg_cancel, r_0]
   calc (pOfs n d j : ℂ) * (pNml n t0 0 * root 5 (j.val : ℤ)) *
           (cJ (pNml n t0 0) * root 5 (-(k.val : ℤ)))
       = (pOfs n d j : ℂ) * (pNml n t0 0 * cJ (pNml n t0 0)) *
           (root 5 (j.val : ℤ) * root 5 (-(k.val : ℤ))) := by ring1
     _ = (pOfs n d j : ℂ) * root 5 ((j.val : ℤ) - (k.val : ℤ)) := by
         rw [hu1, mul_one, ← r_ad, sub_eq_add_neg]
 have h2a : ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (2 * ((j.val : ℤ) - (k.val : ℤ))) = 0 := by
   have : (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (2 * ((j.val : ℤ) - (k.val : ℤ)))) =
       root 5 (-(2 * (k.val : ℤ))) * ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (2 * (j.val : ℤ)) := by
     rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
     rw [mul_left_comm, ← r_ad]; congr 2; ring1
   rw [this, jU, mul_zero]
 have h2b : ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ)))) = 0 := by
   have : (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ))))) =
       root 5 (2 * (k.val : ℤ)) * ∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-(2 * (j.val : ℤ))) := by
     rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
     rw [mul_left_comm, ← r_ad]; congr 2; ring1
   rw [this, kI, mul_zero]
 have horth : ∀ j : Fin 5,
     (1 : ℂ) + root 5 ((j.val : ℤ) - (k.val : ℤ)) + root 5 (-((j.val : ℤ) - (k.val : ℤ))) +
       root 5 (2 * ((j.val : ℤ) - (k.val : ℤ))) +
       root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ)))) =
     if j = k then 5 else 0 := fun j => by
   set δ : ℤ := (j.val : ℤ) - (k.val : ℤ)
   by_cases hjk : j = k
   · subst hjk; simp [δ, r_0]; norm_num
   · rw [if_neg hjk]
     have hnd : ¬ (5 : ℤ) ∣ δ := by
       have := j.isLt; have := k.isLt; have := val_ne_of_ne hjk; dsimp [δ]; omega
     have hg := j8 δ hnd; rw [sum_univ_five] at hg
     have e0 : root 5 (δ * ((0 : Fin 5).val : ℤ)) = 1 := by simp [r_0]
     have e1 : root 5 (δ * ((1 : Fin 5).val : ℤ)) = root 5 δ := by simp
     have e2 : root 5 (δ * ((2 : Fin 5).val : ℤ)) = root 5 (2 * δ) := by
       congr 1; simp [mul_comm]
     have e3 : root 5 (δ * ((3 : Fin 5).val : ℤ)) = root 5 (-(2 * δ)) :=
       (rt_e (by norm_num) _ _).mpr ⟨δ, by change δ * 3 - -(2 * δ) = 5 * δ; ring1⟩
     have e4 : root 5 (δ * ((4 : Fin 5).val : ℤ)) = root 5 (-δ) :=
       (rt_e (by norm_num) _ _).mpr ⟨δ, by change δ * 4 - -δ = 5 * δ; ring1⟩
     rw [e0, e1, e2, e3, e4] at hg; linear_combination hg
 have hcomb : ((5 : ℝ) : ℂ) * ((pIr n d : ℂ) + (((pCnt n t0 d * cJ (pNml n t0 k)).re : ℝ) : ℂ)) =
     ((5 : ℝ) : ℂ) * (pOfs n d k : ℂ) := by
   have hre2 : (2 : ℂ) * (((pCnt n t0 d * cJ (pNml n t0 k)).re : ℝ) : ℂ) =
       pCnt n t0 d * cJ (pNml n t0 k) + cJ (pCnt n t0 d * cJ (pNml n t0 k)) := by
     set w := pCnt n t0 d * cJ (pNml n t0 k)
     apply Complex.ext
     · simp; ring1
     · simp
   have fJ : cJ (pCnt n t0 d * cJ (pNml n t0 k)) = ((2 / 5 : ℝ) : ℂ) * ∑ j : Fin 5,
         (pOfs n d j : ℂ) * root 5 (-((j.val : ℤ) - (k.val : ℤ))) := by
     rw [d8]; simp only [map_mul, map_sum, conj_ofReal, r_cj]
   have aM : ∑ j : Fin 5, (pOfs n d j : ℂ) * ((1 : ℂ) + root 5 ((j.val : ℤ) - (k.val : ℤ)) +
         root 5 (-((j.val : ℤ) - (k.val : ℤ))) +
         root 5 (2 * ((j.val : ℤ) - (k.val : ℤ))) +
         root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ))))) =
       (5 : ℂ) * (pOfs n d k : ℂ) := by
     simp_rw [horth, mul_ite, mul_zero]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]; ring1
   have kL : ∑ j : Fin 5, (pOfs n d j : ℂ) * ((1 : ℂ) + root 5 ((j.val : ℤ) - (k.val : ℤ)) +
         root 5 (-((j.val : ℤ) - (k.val : ℤ))) +
         root 5 (2 * ((j.val : ℤ) - (k.val : ℤ))) +
         root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ))))) =
       (∑ j : Fin 5, (pOfs n d j : ℂ)) +
       (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 ((j.val : ℤ) - (k.val : ℤ))) +
       (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-((j.val : ℤ) - (k.val : ℤ)))) +
       (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (2 * ((j.val : ℤ) - (k.val : ℤ)))) +
       (∑ j : Fin 5, (pOfs n d j : ℂ) * root 5 (-(2 * ((j.val : ℤ) - (k.val : ℤ))))) := by
     simp only [← sum_add_distrib]; refine sum_congr rfl fun j _ => by ring1
   rw [kL, h2a, h2b, add_zero, add_zero] at aM
   have hinr : (5 : ℂ) * (pIr n d : ℂ) = ∑ j : Fin 5, (pOfs n d j : ℂ) := by
     dsimp [pIr]; push_cast; ring1
   push_cast at hre2 d8 fJ ⊢; linear_combination hinr + (5 / 2 : ℂ) * hre2 + (5 / 2 : ℂ) * d8 +
     (5 / 2 : ℂ) * fJ + aM
 have hc' := mul_left_cancel₀ (by norm_num : ((5 : ℝ) : ℂ) ≠ 0) hcomb
 exact_mod_cast hc'
private lemma support_bijection {n : ℕ} (hn : 1 ≤ n) :
   a401089 n = n * ((aSp n).filter (InPentagonDisk n)).card ∧
   extendedPentagonCount n = n * (aSp n).card ∧
   boundedPentagramCount n = n * ((aSp n).filter (SDk n)).card := by
 let pairsOf : Finset (Fin 5 → ℕ) → Finset (Fin (2 * n) × (Fin 5 → ℕ)) := fun F =>
   ((univ : Finset (Fin (2 * n))) ×ˢ F).filter (fun p => p.2 0 % 2 = p.1.val % 2)
 have aW : ∀ step : ℕ, step = 1 ∨ step = 2 → 0 < cos ((step : ℝ) * rp / 5) := by
   rintro _ (rfl|rfl) <;> refine cos_pos_of_mem_Ioo ?_ <;>
     (push_cast; constructor <;> linarith [pi_pos])
 have aY : ∀ F : Finset (Fin 5 → ℕ), (pairsOf F).card = n * F.card := fun F => by
   have aC : ∀ par : ℕ, par < 2 →
       (univ.filter (fun t : Fin (2 * n) => par = t.val % 2)).card = n := fun par hp => by
     let emb : Fin n → Fin (2 * n) := fun i => ⟨2 * i.val + par, by omega⟩
     have himg : univ.filter (fun t : Fin (2 * n) => par = t.val % 2) =
         (univ : Finset (Fin n)).image emb := by
       ext t; simp only [mem_filter, mem_univ, true_and, mem_image, emb]
       refine ⟨fun h => ⟨⟨t.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
       rintro ⟨i, rfl⟩; dsimp; omega
     rw [himg, card_image_of_injective _ (fun a b h => by
       have := congr_arg Fin.val h; dsimp [emb] at this; exact Fin.ext (by omega)),
       card_univ, Fintype.card_fin]
   have hsum : (pairsOf F).card =
       ∑ d ∈ F, (univ.filter (fun t : Fin (2 * n) => d 0 % 2 = t.val % 2)).card := by
     dsimp [pairsOf]; rw [Finset.card_eq_sum_ones, sum_filter, sum_product_right]
     refine sum_congr rfl fun d _ => ?_
     rw [Finset.card_eq_sum_ones, sum_filter]
   rw [hsum, sum_congr rfl (fun d _ => aC (d 0 % 2) (by omega)), sum_const, smul_eq_mul, mul_comm]
 have bD : ∀ step : ℕ, step = 1 ∨ step = 2 → InjOn (pFst n step) (pairsOf (aSp n) : Set _) := by
   intro step BB ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ h₂ heq
   have hs₁ : IsSupportTuple n d₁ :=
     (supportTuple_mem_iff hn d₁).mpr (mem_product.mp (mem_filter.mp h₁).1).2
   have hs₂ : IsSupportTuple n d₂ :=
     (supportTuple_mem_iff hn d₂).mpr (mem_product.mp (mem_filter.mp h₂).1).2
   have hcp := aW step BB; have gF : ∀ (t : Fin (2 * n)) (d : Fin 5 → ℕ), IsSupportTuple n d →
       (∑ z ∈ pFst n step (t, d), z) = (5 : ℂ) * pCnt n t.val d := by
     intro t d hs
     set c := pCnt n t.val d; set r := pIr n d / cos ((step : ℝ) * rp / 5)
     set u := pNml n t.val 0 * root 10 (-(step : ℤ))
     have hr : 0 < r := div_pos (by dsimp [pIr, pOfs]; linarith [hs.2.2]) hcp
     have dJ : (r : ℂ) * u ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
       (mul_ne_zero (r_n0 _ _) (r_n0 _ _))
     dsimp only [pFst]; rw [sum_image (fun a ha b hb hab => by
       have h' := mul_left_cancel₀ dJ (add_left_cancel hab)
       rcases (rt_e (by norm_num) _ _).mp h' with ⟨q, hq⟩
       have := mem_range.mp ha; have := mem_range.mp hb; omega)]
     have h5 : (∑ k ∈ range 5, (c + (r : ℂ) * u * root 5 (k : ℤ))) =
         (5 : ℂ) * c + (r : ℂ) * u * ∑ k : Fin 5, root 5 (1 * (k.val : ℤ)) := by
       simp [sum_univ_five, sum_range_succ]; ring1
     rw [h5, j8 1 (by omega), mul_zero, add_zero]
   have dF : pCnt n t₁.val d₁ = pCnt n t₂.val d₂ := mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
       ((gF t₁ d₁ hs₁).symm.trans ((congr_arg (fun S => ∑ z ∈ S, z) heq).trans
         (gF t₂ d₂ hs₂)))
   set r₁ := pIr n d₁ / cos ((step : ℝ) * rp / 5); set r₂ := pIr n d₂ / cos ((step : ℝ) * rp / 5)
   set u₁ := pNml n t₁.val 0 * root 10 (-(step : ℤ))
   set u₂ := pNml n t₂.val 0 * root 10 (-(step : ℤ))
   have hr₁ : 0 < r₁ := div_pos (by dsimp [pIr, pOfs]; linarith [hs₁.2.2]) hcp
   have hr₂ : 0 < r₂ := div_pos (by dsimp [pIr, pOfs]; linarith [hs₂.2.2]) hcp
   have hmem0 : pCnt n t₁.val d₁ + (r₁ : ℂ) * u₁ * root 5 0 ∈
       pFst n step (t₂, d₂) := by
     rw [← heq]; exact mem_image.mpr ⟨0, by simp, rfl⟩
   rcases mem_image.mp hmem0 with ⟨k, hk, hkeq⟩
   have dE : (r₂ : ℂ) * u₂ * root 5 (k : ℤ) = (r₁ : ℂ) * u₁ := by
     rw [r_0, mul_one, dF] at hkeq; exact add_left_cancel hkeq
   have eW : r₁ = r₂ := by
     have hn' := congr_arg norm dE
     have hu₁n : ‖u₁‖ = 1 := by dsimp [u₁, pNml]; rw [norm_mul, r_nm, r_nm, mul_one]
     have hu₂n : ‖u₂‖ = 1 := by dsimp [u₂, pNml]; rw [norm_mul, r_nm, r_nm, mul_one]
     simp only [norm_mul, norm_real, Real.norm_of_nonneg hr₁.le,
       Real.norm_of_nonneg hr₂.le, hu₁n, hu₂n, r_nm, mul_one] at hn'
     exact hn'.symm
   have mQ : u₂ * root 5 (k : ℤ) = u₁ := by
     rw [← eW] at dE
     exact mul_left_cancel₀ (ofReal_ne_zero.mpr hr₁.ne') (by simpa [mul_assoc] using dE)
   have ht_eq : t₁ = t₂ := by
     have hm : pNml n t₂.val 0 * root 5 (k : ℤ) = pNml n t₁.val 0 := by
       have := congr_arg (· * root 10 (step : ℤ)) mQ
       dsimp only [u₁, u₂] at this; have h10 : root 10 (-(step : ℤ)) * root 10 (step : ℤ) = 1 := by
         rw [← r_ad, neg_add_cancel, r_0]
       have h1 : pNml n t₂.val 0 * root 10 (-(step : ℤ)) * root 5 (k : ℤ) *
           root 10 (step : ℤ) = pNml n t₂.val 0 * root 5 (k : ℤ) *
             (root 10 (-(step : ℤ)) * root 10 (step : ℤ)) := by ring1
       have h2 : pNml n t₁.val 0 * root 10 (-(step : ℤ)) * root 10 (step : ℤ) =
           pNml n t₁.val 0 * (root 10 (-(step : ℤ)) * root 10 (step : ℤ)) := by ring1
       rw [h1, h2, h10, mul_one, mul_one] at this; exact this
     have hk5 := mem_range.mp hk; have gQ : pNml n t₂.val ⟨k, hk5⟩ = pNml n t₁.val 0 :=
       (hR n t₂.val hn ⟨k, hk5⟩).trans (by simpa [mul_comm] using hm)
     dsimp [pNml] at gQ; rcases (rt_e (by omega) _ _).mp gQ with ⟨q, hq⟩
     have h1lt := t₁.isLt; have h2lt := t₂.isLt
     have hd : 2 * (n : ℤ) * ((k : ℤ) - 5 * q) = (t₁.val : ℤ) - (t₂.val : ℤ) := by
       push_cast at hq; linarith
     have := Int.eq_zero_of_abs_lt_dvd ⟨_, hd.symm⟩ (abs_lt.mpr ⟨by omega, by omega⟩)
     exact Fin.ext (by omega)
   subst ht_eq; have hρ_eq : pIr n d₁ = pIr n d₂ := (div_left_inj' hcp.ne').mp eW
   refine Prod.ext rfl (funext fun j => ?_)
   have dV : pOfs n d₁ j = pOfs n d₂ j := by
     rw [← mkPent_fourier_inv hn t₁.val hs₁ j, ← mkPent_fourier_inv hn t₁.val hs₂ j, dF, hρ_eq]
   have hb₁ := hs₁.1 j; have hb₂ := hs₂.1 j; have fE : ∀ d : ℕ, 1 ≤ d → d ≤ 5 * n - 1 →
       rp * (d : ℝ) / (5 * (n : ℝ)) ∈ Set.Icc 0 rp := fun d _ hhi =>
     ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
       exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show d ≤ 5 * n by omega)) pi_pos.le)⟩
   have hang := strictAntiOn_cos.injOn (fE _ hb₁.1 hb₁.2.1)
     (fE _ hb₂.1 hb₂.2.1) dV
   have hd_r : (d₁ j : ℝ) = (d₂ j : ℝ) :=
     mul_left_cancel₀ Real.pi_ne_zero ((div_left_inj' (by positivity)).mp hang)
   exact_mod_cast hd_r
 have bL : ∀ (step : ℕ) (BB : step = 1 ∨ step = 2)
     (t0 : Fin (2 * n)) (d : Fin 5 → ℕ),
     IsSupportTuple n d → d 0 % 2 = t0.val % 2 →
     let c := pCnt n t0.val d
     let r := pIr n d / cos ((step : ℝ) * rp / 5)
     let u := pNml n t0.val 0 * root 10 (-(step : ℤ))
     let v : ℕ → ℂ := fun k => c + (r : ℂ) * u * exp (2 * ↑rp * I * (k : ℂ) / 5)
     0 < r ∧ ‖u‖ = 1 ∧
     (pFst n step (t0, d) : Set ℂ) = v '' (range 5 : Set ℕ) ∧
     (∀ kf : Fin 5, (v kf.val * cJ (pNml n t0.val kf)).re = pOfs n d kf ∧
       (v ((kf.val + step) % 5) * cJ (pNml n t0.val kf)).re = pOfs n d kf) ∧
     (∀ (k : ℕ) (hk : k ∈ range 5), ∃ i j : Fin (5 * n), i ≠ j ∧ regularNGonLine (5 * n) i j =
         {z : ℂ | (z * cJ (pNml n t0.val ⟨k, mem_range.mp hk⟩)).re =
           pOfs n d ⟨k, mem_range.mp hk⟩} ∧
       segment ℝ (regularNGonVertex (5 * n) i) (regularNGonVertex (5 * n) j) =
         {z : ℂ | (z * cJ (pNml n t0.val ⟨k, mem_range.mp hk⟩)).re =
           pOfs n d ⟨k, mem_range.mp hk⟩ ∧ ‖z‖ ≤ 1}) := by
   intro step BB t0 d hs aD c r u v
   have hcp := aW step BB; have hr : 0 < r := div_pos (by dsimp [pIr, pOfs]; linarith [hs.2.2]) hcp
   have hu : ‖u‖ = 1 := by
     dsimp [u, pNml]; rw [norm_mul, r_nm, r_nm, mul_one]
   have jJ : (pFst n step (t0, d) : Set ℂ) = v '' (range 5 : Set ℕ) := by
     dsimp only [pFst]; rw [coe_image]; rfl
   have dB : ∀ kf : Fin 5, u * root 10 (2 * (kf.val : ℤ) + (step : ℤ)) =
       pNml n t0.val kf := fun kf => by
     dsimp [u]; rw [mul_assoc, ← r_ad, show -(step : ℤ) + (2 * kf.val + step) =
       2 * (kf.val : ℤ) by ring1, show root 10 (2 * (kf.val : ℤ)) = root 5 (kf.val : ℤ) from by
         simpa [mul_comm] using rml (by norm_num : 2 ≠ 0) 5 (kf.val : ℤ),
       ← hR n t0.val hn kf]
   have hrc : r * cos ((step : ℝ) * rp / 5) = pIr n d := div_mul_cancel₀ _ hcp.ne'
   have hre : ∀ kf : Fin 5, (v kf.val * cJ (pNml n t0.val kf)).re = pOfs n d kf ∧
       (v ((kf.val + step) % 5) * cJ (pNml n t0.val kf)).re = pOfs n d kf := fun kf => by
     have dA : ∀ k : ℕ, v k = c + (r : ℂ) * u * root 5 (k : ℤ) := fun _ => rfl
     have en := regular_edge_normal c u r hr hu kf.val; rcases BB with rfl|rfl
     · have e := en.1.2.2; push_cast [one_mul] at dB hrc
       rw [dA, dA, ← dB kf]; rw [e.1, e.2, hrc, dB kf,
         mkPent_fourier_inv hn t0.val hs kf]; exact ⟨rfl, rfl⟩
     · have e := en.2.2.2; push_cast at dB hrc
       rw [dA, dA, ← dB kf]; rw [e.1, e.2, hrc, dB kf,
         mkPent_fourier_inv hn t0.val hs kf]; exact ⟨rfl, rfl⟩
   refine ⟨hr, hu, jJ, hre, fun k hk => ?_⟩
   set kf : Fin 5 := ⟨k, mem_range.mp hk⟩; have hb := hs.1 kf
   obtain ⟨i, j, hij, hl, hsg⟩ := chord_support_eq (m := 5 * n) (by omega)
     (t0.val + 2 * n * k) (d kf) hb.1 hb.2.1
     (by rw [show t0.val + 2 * n * k = t0.val + 2 * (n * k) by ring1, add_mul_mod_self_left, hb.2.2,
                                                                aD])
   have htk : root (2 * (5 * n)) ((t0.val + 2 * n * k : ℕ) : ℤ) = pNml n t0.val kf := by
     dsimp [pNml, kf]; rw [show 2 * (5 * n) = 10 * n by ring1]
   have hdk : cos (rp * (d kf : ℝ) / ((5 * n : ℕ) : ℝ)) = pOfs n d kf := by
     dsimp [pOfs]; push_cast; rfl
   rw [htk, hdk] at hl hsg; exact ⟨i, j, hij, hl, hsg⟩
 have gC : ∀ (step : ℕ) (BB : step = 1 ∨ step = 2) (bounded : Bool) (P : Finset ℂ)
     (c u : ℂ) (r : ℝ), 0 < r → ‖u‖ = 1 →
     let v : ℕ → ℂ := fun k => c + (r : ℂ) * u * exp (2 * ↑rp * I * (k : ℂ) / 5)
     (P : Set ℂ) = v '' (range 5 : Set ℕ) →
     (∀ k ∈ range 5, ∃ i j : Fin (5 * n), i ≠ j ∧ segment ℝ (v k) (v ((k + step) % 5)) ⊆
         if bounded then segment ℝ (regularNGonVertex (5 * n) i) (regularNGonVertex (5 * n) j)
         else regularNGonLine (5 * n) i j) →
     ∃ p ∈ pairsOf (aSp n), pFst n step p = P ∧
       (bounded = true → (step = 1 → InPentagonDisk n p.2) ∧ (step = 2 → SDk n p.2)) := by
   intro step BB bounded P c u r hr hu v hP hedges
   have hcp := aW step BB; have jB : ∀ k : Fin 5, ∃ t < 10 * n, ∃ d : ℕ,
       1 ≤ d ∧ d ≤ 5 * n - 1 ∧ d % 2 = t % 2 ∧
       u * root 10 (2 * (k.val : ℤ) + (step : ℤ)) = root (10 * n) (t : ℤ) ∧
       r * cos ((step : ℝ) * rp / 5) + (c * cJ (root (10 * n) (t : ℤ))).re =
           cos (rp * (d : ℝ) / (5 * (n : ℝ))) ∧
       (bounded = true → ‖v k.val‖ ≤ 1 ∧ ‖v ((k.val + step) % 5)‖ ≤ 1) := fun k => by
     obtain ⟨i, j, hij, aB⟩ := hedges k.val (mem_range.mpr k.isLt)
     obtain ⟨t', ht', d', hd1, hd2, aD', hl, hsg⟩ := chord_to_support hij
     rw [show 2 * (5 * n) = 10 * n by ring1] at ht' hl hsg
     have bQ :
         (v k.val * cJ (root (10 * n) (t' : ℤ))).re = cos (rp * (d' : ℝ) / (5 * (n : ℝ))) ∧
         (v ((k.val + step) % 5) * cJ (root (10 * n) (t' : ℤ))).re =
           cos (rp * (d' : ℝ) / (5 * (n : ℝ))) ∧
         (bounded = true → ‖v k.val‖ ≤ 1 ∧ ‖v ((k.val + step) % 5)‖ ≤ 1) := by
       have hl1 := aB (left_mem_segment ℝ _ _); have hl2 := aB (right_mem_segment ℝ _ _)
       cases bounded
       · simp only [false_eq_true, ↓reduceIte, hl, Nat.cast_mul, cast_ofNat] at hl1 hl2
         exact ⟨hl1, hl2, fun h => by cases h⟩
       · simp only [↓reduceIte, hsg, Nat.cast_mul, cast_ofNat] at hl1 hl2
         exact ⟨hl1.1, hl2.1, fun _ => ⟨hl1.2, hl2.2⟩⟩
     have en := regular_edge_normal c u r hr hu k.val
     have hen : v k.val ≠ v ((k.val + step) % 5) ∧
         ‖u * root 10 (2 * (k.val : ℤ) + (step : ℤ))‖ = 1 ∧
         (v k.val * cJ (u * root 10 (2 * (k.val : ℤ) + (step : ℤ)))).re =
           r * cos ((step : ℝ) * rp / 5) +
             (c * cJ (u * root 10 (2 * (k.val : ℤ) + (step : ℤ)))).re ∧
         (v ((k.val + step) % 5) * cJ (u * root 10 (2 * (k.val : ℤ) + (step : ℤ)))).re =
           r * cos ((step : ℝ) * rp / 5) +
             (c * cJ (u * root 10 (2 * (k.val : ℤ) + (step : ℤ)))).re := by
       rcases BB with rfl|rfl
       · have := en.1; simp only [one_mul, cast_one] at this ⊢; exact this
       · have := en.2; simp only [cast_ofNat] at this ⊢; exact this
     rcases unit_normal_unique hen.1 hen.2.1 (r_nm _ _) hen.2.2.1 hen.2.2.2
       bQ.1 bQ.2.1 with ⟨eu, eh⟩|⟨eu, eh⟩
     · exact ⟨t', ht', d', hd1, hd2, aD', eu, by rwa [eu] at eh, bQ.2.2⟩
     · set t'' := (t' + 5 * n) % (10 * n)
       set d'' := 5 * n - d'; have hrt : -root (10 * n) (t' : ℤ) = root (10 * n) (t'' : ℤ) := by
         rw [show 10 * n = 2 * (5 * n) by ring1, ← r_ah (by omega : 0 < 5 * n),
           show 2 * (5 * n) = 10 * n by ring1]
         refine (rt_e (by omega) _ _).mpr ?_
         set qt := (t' + 5 * n) / (10 * n)
         have hmd : (t'' : ℤ) + 10 * (n : ℤ) * (qt : ℤ) = (t' : ℤ) + 5 * (n : ℤ) := by
           have hz : ((t'' + 10 * n * qt : ℕ) : ℤ) = ((t' + 5 * n : ℕ) : ℤ) :=
             by exact_mod_cast mod_add_div (t' + 5 * n) (10 * n)
           push_cast at hz; linarith
         exact ⟨(qt : ℤ), by push_cast; linarith⟩
       have hcd : -cos (rp * (d' : ℝ) / (5 * (n : ℝ))) = cos (rp * (d'' : ℝ) / (5 * (n : ℝ))) := by
         have hn' : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
         dsimp [d'']; rw [Nat.cast_sub (by omega),
           show rp * (((5 * n : ℕ) : ℝ) - (d' : ℝ)) / (5 * (n : ℝ)) =
             rp - rp * (d' : ℝ) / (5 * (n : ℝ)) by push_cast; field_simp,
           cos_pi_sub]
       rw [hrt] at eu; rw [eu, hcd] at eh; set qt := (t' + 5 * n) / (10 * n)
       have hmd2 : t'' + 10 * n * qt = t' + 5 * n := mod_add_div (t' + 5 * n) (10 * n)
       have hev10 : (10 * n * qt) % 2 = 0 := by
         rw [show 10 * n * qt = 2 * (5 * n * qt) by ring1]; omega
       exact ⟨t'', mod_lt _ (by omega), d'', by omega, by omega,
         by omega, eu, eh, bQ.2.2⟩
   choose tf htf df hdf1 hdf2 hdpf huf hhf hbf using jB
   set t0 : Fin (2 * n) := ⟨tf 0 % (2 * n), mod_lt _ (by omega)⟩
   set k0 : Fin 5 := ⟨tf 0 / (2 * n), div_lt_of_lt_mul (by linarith [htf 0])⟩
   let d : Fin 5 → ℕ := fun j => df (j - k0)
   have cR : ∀ j : Fin 5, pNml n t0.val j = root (10 * n) (tf (j - k0) : ℤ) := fun j => by
     rw [← huf (j - k0)]
     have h0 := huf 0; simp only [val_zero, Nat.cast_zero, mul_zero, zero_add] at h0
     have hu_eq : u = root (10 * n) (tf 0 : ℤ) * root 10 (-(step : ℤ)) := by
       rw [← h0, mul_assoc, ← r_ad, add_neg_cancel, r_0, mul_one]
     rw [hu_eq, mul_assoc, ← r_ad,
       show -(step : ℤ) + (2 * ((j - k0).val : ℤ) + step) = 2 * ((j - k0).val : ℤ) by ring1,
       show root 10 (2 * ((j - k0).val : ℤ)) = root 5 ((j - k0).val : ℤ) from by
         simpa [mul_comm] using rml (by norm_num : 2 ≠ 0) 5 ((j - k0).val : ℤ),
       show root 5 ((j - k0).val : ℤ) = root (10 * n) (2 * (n : ℤ) * ((j - k0).val : ℤ)) from by
           rw [show 10 * n = (2 * n) * 5 by ring1,
             show 2 * (n : ℤ) * ((j - k0).val : ℤ) =
               ((2 * n : ℕ) : ℤ) * ((j - k0).val : ℤ) by push_cast; ring1]
           exact (rml (by omega : 2 * n ≠ 0) 5 _).symm,
       ← r_ad]
     dsimp [pNml, t0, k0]
     refine (rt_e (by omega) _ _).mpr ?_
     set r0 := tf 0 % (2 * n); set q0 := tf 0 / (2 * n)
     have eM : (tf 0 : ℤ) = (r0 : ℤ) + 2 * (n : ℤ) * (q0 : ℤ) := by
       have hz : ((r0 + 2 * n * q0 : ℕ) : ℤ) = (tf 0 : ℤ) :=
         by exact_mod_cast mod_add_div (tf 0) (2 * n)
       push_cast at hz; linarith
     obtain ⟨q, hq⟩ : (5 : ℤ) ∣ (((j - k0).val : ℤ) - ((j.val : ℤ) - (k0.val : ℤ))) := by
       rw [val_sub]; have := j.isLt; have := k0.isLt; omega
     have hk0v : (k0.val : ℤ) = (q0 : ℤ) := rfl
     have hq' : ((j - k0).val : ℤ) = (j.val : ℤ) - (q0 : ℤ) + 5 * q := by linarith
     have hce : (r0 : ℤ) + 2 * (n : ℤ) * (j.val : ℤ) -
         ((tf 0 : ℤ) + 2 * (n : ℤ) * ((j - k0).val : ℤ)) = ((10 * n : ℕ) : ℤ) * (-q) := by
       rw [hq', eM]; simp only [Nat.cast_mul, cast_ofNat]; ring1
     exact ⟨-q, hce⟩
   have bR : ∀ j : Fin 5, d j % 2 = t0.val % 2 := fun j => by
     rcases (rt_e (by omega) _ _).mp (cR j) with ⟨q, hq⟩
     dsimp [d]; rw [hdpf (j - k0)]; dsimp [pNml, t0] at hq ⊢
     have hq' : (tf (j - k0) : ℤ) - ((tf 0 % (2 * n) : ℕ) : ℤ) =
         2 * ((n : ℤ) * (j.val : ℤ) - 5 * (n : ℤ) * q) :=
           by rw [Int.natCast_emod]; push_cast at hq ⊢; linear_combination -hq
     have : (tf (j - k0) : ℤ) % 2 = ((tf 0 % (2 * n) : ℕ) : ℤ) % 2 := by omega
     omega
   have fF : ∀ j : Fin 5, pOfs n d j = r * cos ((step : ℝ) * rp / 5) +
         (c * cJ (pNml n t0.val j)).re := fun j => by
     dsimp [pOfs, d]; rw [cR j, hhf (j - k0)]
   have cW : ∀ j : Fin 5, ((2 * (c * cJ (pNml n t0.val j)).re : ℝ) : ℂ) =
         c * cJ (pNml n t0.val 0) * root 5 (-(j.val : ℤ)) +
         cJ c * pNml n t0.val 0 * root 5 (j.val : ℤ) := fun j => by
     have h2r : ∀ w : ℂ, ((2 * w.re : ℝ) : ℂ) = w + cJ w := fun w => by
       apply Complex.ext
       · simp; ring1
       · simp
     rw [h2r, hR n t0.val hn j]; simp only [map_mul, Complex.conj_conj, r_cj]; rw [neg_neg]; ring1
   have bC : IsSupportTuple n d := by
     refine ⟨fun j => ⟨hdf1 _, hdf2 _, by rw [bR j, bR 0]⟩, ?_, ?_⟩
     · simp_rw [j9 hn]
       have hce : ∀ j : Fin 5, ((2 * cos (rp * (d j : ℝ) / (5 * (n : ℝ))) : ℝ) : ℂ) =
           ((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) +
             (c * cJ (pNml n t0.val 0) * root 5 (-(j.val : ℤ)) +
               cJ c * pNml n t0.val 0 * root 5 (j.val : ℤ)) := fun j => by
         have := fF j; dsimp [pOfs] at this; rw [← cW j, this]; push_cast; ring1
       refine (sum_congr rfl fun j _ => congr_arg _ (hce j)).trans ?_
       have bU : (∑ j : Fin 5, root 5 (2 * (j.val : ℤ)) *
           (((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) +
             (c * cJ (pNml n t0.val 0) * root 5 (-(j.val : ℤ)) +
               cJ c * pNml n t0.val 0 * root 5 (j.val : ℤ)))) =
           ((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) *
             (∑ j : Fin 5, root 5 (2 * (j.val : ℤ))) +
           c * cJ (pNml n t0.val 0) * (∑ j : Fin 5, root 5 (1 * (j.val : ℤ))) +
           cJ c * pNml n t0.val 0 * (∑ j : Fin 5, root 5 (3 * (j.val : ℤ))) := by
         simp only [mul_sum, ← sum_add_distrib]
         refine sum_congr rfl fun j _ => ?_
         have a1 : root 5 (2 * (j.val : ℤ)) * root 5 (-(j.val : ℤ)) =
             root 5 (1 * (j.val : ℤ)) := by rw [← r_ad]; congr 1; ring1
         have a2 : root 5 (2 * (j.val : ℤ)) * root 5 (j.val : ℤ) =
             root 5 (3 * (j.val : ℤ)) := by rw [← r_ad]; congr 1; ring1
         linear_combination c * cJ (pNml n t0.val 0) * a1 + cJ c * pNml n t0.val 0 * a2
       rw [bU, j8 2 (by omega), j8 1 (by omega), j8 3 (by omega)]; simp
     · have fB : (∑ j : Fin 5, pOfs n d j) = 5 * (r * cos ((step : ℝ) * rp / 5)) := by
         simp_rw [fF, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
         have h0 : (∑ j : Fin 5, (c * cJ (pNml n t0.val j)).re) = 0 := by
           rw [← Complex.re_sum]; have : (∑ j : Fin 5, c * cJ (pNml n t0.val j)) =
               c * cJ (pNml n t0.val 0) * ∑ j : Fin 5, root 5 ((-1 : ℤ) * (j.val : ℤ)) := by
             rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
             rw [hR n t0.val hn j, map_mul, r_cj, neg_one_mul]; ring1
           rw [this, j8 (-1) (by omega), mul_zero, zero_re]
         rw [h0]; push_cast; ring1
       dsimp [pOfs] at fB; rw [fB]; positivity
   have hρ_val : pIr n d = r * cos ((step : ℝ) * rp / 5) := by
     dsimp [pIr]; have h0 : (∑ j : Fin 5, (c * cJ (pNml n t0.val j)).re) = 0 := by
       rw [← Complex.re_sum]; have : (∑ j : Fin 5, c * cJ (pNml n t0.val j)) =
           c * cJ (pNml n t0.val 0) * ∑ j : Fin 5, root 5 ((-1 : ℤ) * (j.val : ℤ)) := by
         rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
         rw [hR n t0.val hn j, map_mul, r_cj, neg_one_mul]; ring1
       rw [this, j8 (-1) (by omega), mul_zero, zero_re]
     simp_rw [fF, sum_add_distrib, h0, add_zero, sum_const,
       card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring1
   have nT : pCnt n t0.val d = c := by
     dsimp [pCnt]; have hu1 : cJ (pNml n t0.val 0) * pNml n t0.val 0 = 1 := by
       dsimp [pNml]; rw [r_cj, ← r_ad, neg_add_cancel, r_0]
     have h2 : (∑ j : Fin 5, (2 : ℂ) * (pOfs n d j : ℂ) * pNml n t0.val j) = (5 : ℂ) * c := by
       have aK : ∀ j : Fin 5, (2 : ℂ) * (pOfs n d j : ℂ) * pNml n t0.val j =
             ((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) *
               pNml n t0.val 0 * root 5 (1 * (j.val : ℤ)) +
             c + cJ c * (pNml n t0.val 0) ^ 2 * root 5 (2 * (j.val : ℤ)) := fun j => by
         rw [fF j, show (2 : ℂ) * (((r * cos ((step : ℝ) * rp / 5) +
               (c * cJ (pNml n t0.val j)).re : ℝ) : ℂ)) =
             ((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) +
               ((2 * (c * cJ (pNml n t0.val j)).re : ℝ) : ℂ) by
             push_cast; ring1, cW j, hR n t0.val hn j]
         have b1 : root 5 (-(j.val : ℤ)) * root 5 (j.val : ℤ) = 1 := by
           rw [← r_ad, neg_add_cancel, r_0]
         have b2 : root 5 (j.val : ℤ) * root 5 (j.val : ℤ) = root 5 (2 * (j.val : ℤ)) := by
           rw [← r_ad]; congr 1; ring1
         rw [one_mul]
         calc (((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) +
                 (c * cJ (pNml n t0.val 0) * root 5 (-(j.val : ℤ)) +
                   cJ c * pNml n t0.val 0 * root 5 (j.val : ℤ))) *
               (pNml n t0.val 0 * root 5 (j.val : ℤ))
             = ((2 * (r * cos ((step : ℝ) * rp / 5)) : ℝ) : ℂ) *
                 pNml n t0.val 0 * root 5 (j.val : ℤ) +
               c * (cJ (pNml n t0.val 0) * pNml n t0.val 0) *
                 (root 5 (-(j.val : ℤ)) * root 5 (j.val : ℤ)) +
               cJ c * pNml n t0.val 0 ^ 2 * (root 5 (j.val : ℤ) * root 5 (j.val : ℤ)) := by ring1
           _ = _ := by rw [hu1, b1, b2, mul_one, mul_one]
       simp_rw [aK, sum_add_distrib, ← mul_sum, j8 1 (by omega), j8 2 (by omega),
         mul_zero, zero_add, add_zero, sum_const, card_univ,
         Fintype.card_fin, nsmul_eq_mul]; norm_num
     have : ((2 / 5 : ℝ) : ℂ) * (∑ j : Fin 5, (pOfs n d j : ℂ) * pNml n t0.val j) =
         ((1 / 5 : ℝ) : ℂ) * ∑ j : Fin 5, (2 : ℂ) * (pOfs n d j : ℂ) * pNml n t0.val j := by
       rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by push_cast; ring1
     rw [this, h2]; push_cast; ring1
   have mJ : pFst n step (t0, d) = P := by
     apply coe_injective
     rw [hP]; dsimp only [pFst]; rw [coe_image, nT, hρ_val, mul_div_cancel_right₀ r hcp.ne']
     have hu' : pNml n t0.val 0 * root 10 (-(step : ℤ)) = u * root 5 (-(k0.val : ℤ)) := by
       have h0 := cR 0; rw [zero_sub, ← huf (-k0)] at h0; rw [h0, mul_assoc, ← r_ad,
         show 2 * ((-k0).val : ℤ) + step + -(step : ℤ) = 2 * ((-k0).val : ℤ) by ring1,
         show root 10 (2 * ((-k0).val : ℤ)) = root 5 ((-k0).val : ℤ) from by
           simpa [mul_comm] using rml (by norm_num : 2 ≠ 0) 5 ((-k0).val : ℤ)]
       congr 1; refine (rt_e (by norm_num) _ _).mpr ?_
       rcases (by generalize k0 = x; fin_cases x <;>
                   simp : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4) with ek|ek|ek|ek|ek <;>
         rw [ek] <;>
         [exact ⟨0, by norm_num⟩; exact ⟨1,
                        by rw [show (-1 : Fin 5) = 4 from rfl]; norm_num⟩; exact ⟨1,
           by rw [show (-2 : Fin 5) = 3 from rfl]; norm_num⟩; exact ⟨1,
           by rw [show (-3 : Fin 5) = 2 from rfl]; norm_num⟩; exact ⟨1,
           by rw [show (-4 : Fin 5) = 1 from rfl]; norm_num⟩]
     rw [hu']; ext z; simp only [Set.mem_image, mem_coe, mem_range]
     have dA : ∀ k : ℕ, v k = c + (r : ℂ) * u * root 5 (k : ℤ) := fun _ => rfl
     simp_rw [dA]
     refine ⟨?_, ?_⟩
     · rintro ⟨k, hk, rfl⟩
       refine ⟨(k + 5 - k0.val) % 5, mod_lt _ (by norm_num), ?_⟩
       simp only [mul_assoc, ← r_ad]; congr 3
       refine (rt_e (by norm_num) _ _).mpr ?_
       exact Int.dvd_iff_emod_eq_zero.mpr (by have := k0.isLt; omega)
     · rintro ⟨k, hk, rfl⟩
       refine ⟨(k + k0.val) % 5, mod_lt _ (by norm_num), ?_⟩
       simp only [mul_assoc, ← r_ad]; congr 3
       refine (rt_e (by norm_num) _ _).mpr ?_
       exact Int.dvd_iff_emod_eq_zero.mpr (by have := k0.isLt; omega)
   have nM : (t0, d) ∈ pairsOf (aSp n) := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,
       (supportTuple_mem_iff hn d).mp bC⟩, bR 0⟩
   refine ⟨(t0, d), nM, mJ, fun hb => ?_⟩
   obtain ⟨_, _, _, hre_v, _⟩ := bL step BB t0 d bC (bR 0)
   have kG : ∀ z ∈ P, ‖z‖ ≤ 1 := fun z hz => by
     have : z ∈ (P : Set ℂ) := hz; rw [hP] at this; rcases this with ⟨k, hk, rfl⟩
     exact (hbf ⟨k, mem_range.mp hk⟩ hb).1
   have cX : ∀ (sf : Fin 5), sf.val = step → ∀ j : Fin 5,
       2 * step * n ≤ d j + d (j + sf) ∧ d j ≤ d (j + sf) + 2 * step * n ∧
       d (j + sf) ≤ d j + 2 * step * n ∧ d j + d (j + sf) ≤ (10 - 2 * step) * n := by
     intro sf hsf j
     set c' := pCnt n t0.val d; set r' := pIr n d / cos ((step : ℝ) * rp / 5)
     set u' := pNml n t0.val 0 * root 10 (-(step : ℤ)); set w := c' + (r' : ℂ) * u' *
       exp (2 * ↑rp * I * (((j + sf).val : ℕ) : ℂ) / 5)
     have mO : w ∈ P := by
       rw [← mJ]; exact mem_image.mpr ⟨(j + sf).val, mem_range.mpr (j + sf).isLt, rfl⟩
     have dZ : (j.val + step) % 5 = (j + sf).val := by rw [val_add, hsf]
     have hw1 : (w * cJ (pNml n t0.val j)).re = pOfs n d j := by
       simpa [w, c', r', u', dZ] using (hre_v j).2
     have hw2 : (w * cJ (pNml n t0.val j * root 5 (step : ℤ))).re = pOfs n d (j + sf) := by
       have hnu : pNml n t0.val (j + sf) = pNml n t0.val j * root 5 (step : ℤ) := by
         rw [hR n t0.val hn (j + sf), hR n t0.val hn j, mul_assoc, ← r_ad]; congr 1
         refine (rt_e (by norm_num) _ _).mpr ?_
         rw [val_add, hsf]; exact ⟨-((j.val + step) / 5 : ℤ), by omega⟩
       rw [← hnu]; exact (hre_v (j + sf)).1
     exact (support_vertex_norm_le_one_iff hn BB ⟨(bC.1 j).1, (bC.1 j).2.1⟩
       ⟨(bC.1 (j + sf)).1, (bC.1 (j + sf)).2.1⟩ (r_nm _ _) hw1 hw2).mp
         (kG w mO)
   exact ⟨fun hs1 => by subst hs1; exact cX 1 rfl,
          fun hs2 => by subst hs2; exact cX 2 rfl⟩
 have eT : ∀ (i j : Fin (5 * n)) {p q : ℂ},
     p ∈ regularNGonLine (5 * n) i j → q ∈ regularNGonLine (5 * n) i j →
     segment ℝ p q ⊆ regularNGonLine (5 * n) i j := by
   rintro i j p q ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ z hz
   simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul] at hz
   rcases hz with ⟨t, _, rfl⟩
   exact ⟨(1 - t) * s₁ + t * s₂, by push_cast; ring1⟩
 have eH : ∀ (step : ℕ) (sf : Fin 5) (hsf : sf.val = step)
     (BB : step = 1 ∨ step = 2) {t0 : Fin (2 * n)} {d : Fin 5 → ℕ}
     (hs : IsSupportTuple n d) (aD : d 0 % 2 = t0.val % 2)
     (fH : ∀ j : Fin 5, 2 * step * n ≤ d j + d (j + sf) ∧ d j ≤ d (j + sf) + 2 * step * n ∧
       d (j + sf) ≤ d j + 2 * step * n ∧ d j + d (j + sf) ≤ (10 - 2 * step) * n),
     ∃ c u : ℂ, ∃ r : ℝ, 0 < r ∧ ‖u‖ = 1 ∧
       (pFst n step (t0, d) : Set ℂ) = (fun k : ℕ => c + (r : ℂ) * u *
         exp (2 * ↑rp * I * (k : ℂ) / 5)) '' (range 5 : Set ℕ) ∧
       ∀ k ∈ range 5, ∃ i j : Fin (5 * n), i ≠ j ∧
         segment ℝ (c + (r : ℂ) * u * exp (2 * ↑rp * I * (k : ℂ) / 5))
           (c + (r : ℂ) * u * exp (2 * ↑rp * I * (((k + step) % 5 : ℕ) : ℂ) / 5)) ⊆
           segment ℝ (regularNGonVertex (5 * n) i) (regularNGonVertex (5 * n) j) := by
   intro step sf hsf BB t0 d hs aD fH
   obtain ⟨hr, hu, jJ, hre, hch⟩ := bL step BB t0 d hs aD
   have hvn : ∀ m : Fin 5, ‖pCnt n t0.val d + ((pIr n d / cos ((step : ℝ) * rp / 5) : ℝ) : ℂ) *
         (pNml n t0.val 0 * root 10 (-(step : ℤ))) *
         exp (2 * ↑rp * I * (m.val : ℂ) / 5)‖ ≤ 1 := fun m => by
     set j0 := m - sf; have hme : (j0.val + step) % 5 = m.val := by
       rw [← hsf, ← val_add, sub_add_cancel]
     have hnu : pNml n t0.val m = pNml n t0.val j0 * root 5 (step : ℤ) := by
       rw [hR n t0.val hn m, hR n t0.val hn j0, mul_assoc, ← r_ad]
       exact congr_arg _ ((rt_e (by norm_num) _ _).mpr
         ⟨-((j0.val + step) / 5 : ℤ), by rw [← hme]; omega⟩)
     have hd_j := fH j0; rw [sub_add_cancel] at hd_j
     exact (support_vertex_norm_le_one_iff hn BB ⟨(hs.1 j0).1, (hs.1 j0).2.1⟩
       ⟨(hs.1 m).1, (hs.1 m).2.1⟩ (r_nm _ _) (by have := (hre j0).2; rwa [hme] at this)
       (by have := (hre m).1; rwa [hnu] at this)).mpr hd_j
   refine ⟨_, _, _, hr, hu, jJ, fun k hk => ?_⟩
   obtain ⟨i, j, hij, _, hsg⟩ := hch k hk; exact ⟨i, j, hij, hsg ▸ g7
     ⟨(hre ⟨k, mem_range.mp hk⟩).1, hvn ⟨k, mem_range.mp hk⟩⟩
     ⟨(hre ⟨k, mem_range.mp hk⟩).2, hvn ⟨(k + step) % 5, mod_lt _ (by norm_num)⟩⟩⟩
 have hset1 : {P : Finset ℂ | IsBoundedRegularPentagon (5 * n) P} =
     (((pairsOf ((aSp n).filter (InPentagonDisk n))).image
       (pFst n 1) : Finset (Finset ℂ)) : Set (Finset ℂ)) := by
   ext P; simp only [coe_image, Set.mem_image, mem_coe]; constructor
   · rintro ⟨c, u, r, hr, hu, hP, he⟩
     obtain ⟨p, hp, rfl, hd⟩ := gC 1 (Or.inl rfl) true P c u r hr hu hP (by simpa using he)
     obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
     exact ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp1).1,
       mem_filter.mpr ⟨(mem_product.mp hp1).2, (hd rfl).1 rfl⟩⟩, hp2⟩, rfl⟩
   · rintro ⟨⟨t0, d⟩, hp, rfl⟩
     obtain ⟨hp1, aD⟩ := mem_filter.mp hp
     obtain ⟨hda, hdk⟩ := mem_filter.mp (mem_product.mp hp1).2
     obtain ⟨c, u, r, hr, hu, hP,
       he⟩ := eH 1 1 rfl (Or.inl rfl) ((supportTuple_mem_iff hn d).mpr hda) aD (fun j => by
       have := hdk j; omega)
     exact ⟨c, u, r, hr, hu, hP, fun k hk => by simpa only [one_mul] using he k hk⟩
 have hset2 : {P : Finset ℂ | IsExtendedRegularPentagon (5 * n) P} = (((pairsOf (aSp n)).image
       (pFst n 1) : Finset (Finset ℂ)) : Set (Finset ℂ)) := by
   ext P; simp only [coe_image, Set.mem_image, mem_coe]; constructor
   · rintro ⟨c, u, r, hr, hu, hP, he⟩
     obtain ⟨p, hp, rfl, _⟩ := gC 1 (Or.inl rfl) false P c u r hr hu hP (by simpa using he)
     exact ⟨p, hp, rfl⟩
   · rintro ⟨⟨t0, d⟩, hp, rfl⟩
     obtain ⟨hp1, aD⟩ := mem_filter.mp hp; obtain ⟨hr, hu, jJ, hre, hch⟩ := bL 1 (Or.inl rfl) t0 d
       ((supportTuple_mem_iff hn d).mpr (mem_product.mp hp1).2) aD
     refine ⟨_, _, _, hr, hu, jJ, fun k hk => ?_⟩
     obtain ⟨i, j, hij, hl, _⟩ := hch k hk
     exact ⟨i, j, hij, eT i j (hl ▸ (hre ⟨k, mem_range.mp hk⟩).1)
       (hl ▸ (hre ⟨k, mem_range.mp hk⟩).2)⟩
 have hset3 : {P : Finset ℂ | IsBoundedRegularPentagram (5 * n) P} =
     (((pairsOf ((aSp n).filter (SDk n))).image
       (pFst n 2) : Finset (Finset ℂ)) : Set (Finset ℂ)) := by
   ext P; simp only [coe_image, Set.mem_image, mem_coe]; constructor
   · rintro ⟨c, u, r, hr, hu, hP, he⟩
     obtain ⟨p, hp, rfl, hd⟩ := gC 2 (Or.inr rfl) true P c u r hr hu hP (by simpa using he)
     obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
     exact ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp1).1,
       mem_filter.mpr ⟨(mem_product.mp hp1).2, (hd rfl).2 rfl⟩⟩, hp2⟩, rfl⟩
   · rintro ⟨⟨t0, d⟩, hp, rfl⟩
     obtain ⟨hp1, aD⟩ := mem_filter.mp hp
     obtain ⟨hda, hdk⟩ := mem_filter.mp (mem_product.mp hp1).2
     exact eH 2 2 rfl (Or.inr rfl) ((supportTuple_mem_iff hn d).mpr hda) aD (fun j => by
       have := hdk j; omega)
 have cV : ∀ (Q : (Fin 5 → ℕ) → Prop) [DecidablePred Q],
     pairsOf ((aSp n).filter Q) ⊆ pairsOf (aSp n) := by
   intro Q _ p hp
   simp only [pairsOf, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
 refine ⟨?_, ?_, ?_⟩
 · dsimp [a401089]; rw [hset1, Set.ncard_coe_finset,
     card_image_of_injOn ((bD 1 (Or.inl rfl)).mono (coe_subset.mpr (cV _))), aY]
 · dsimp [extendedPentagonCount]; rw [hset2, Set.ncard_coe_finset,
     card_image_of_injOn (bD 1 (Or.inl rfl)), aY]
 · dsimp [boundedPentagramCount]; rw [hset3, Set.ncard_coe_finset,
     card_image_of_injOn ((bD 2 (Or.inr rfl)).mono (coe_subset.mpr (cV _))), aY]

/-- **Theorem 3 (Invariance Under Full Euclidean Similarities).** For every regular `m`-gon and
every orientation-preserving or orientation-reversing Euclidean similarity `f =
similarityMap a b conjFlag` (`a ≠ 0`) of `ℂ`,
the count of regular pentagons bounded by its sides and diagonals is independent of the choice of
model regular `m`-gon. -/
theorem boundedRegularPentagon_similarity_invariant (m : ℕ) {a b : ℂ} (ha : a ≠ 0)
    (conjFlag : Bool) :
    Set.ncard {P : Finset ℂ | IsBoundedRegularPentagonIn m (similarityMap a b conjFlag) P} =
      Set.ncard {P : Finset ℂ | IsBoundedRegularPentagon m P} := by
  have nN : ∀ {a' b' : ℂ}, a' ≠ 0 → ∀ (cf : Bool) (g : ℂ → ℂ) {P : Finset ℂ},
      IsBoundedRegularPentagonIn m g P →
      IsBoundedRegularPentagonIn m (fun z => similarityMap a' b' cf (g z))
        (P.image (similarityMap a' b' cf)) := by
    intro a' b' ha' cf g P ⟨c, u, r, hr, hu, hP, he⟩
    have han : 0 < ‖a'‖ := norm_pos_iff.mpr ha'
    let f := similarityMap a' b' cf
    have fA : ∀ p q : ℂ, f '' segment ℝ p q = segment ℝ (f p) (f q) := fun p q => by
      ext z; simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, real_smul]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        cases cf <;> simp [f, similarityMap, map_add, map_mul, conj_ofReal] <;> ring1
      · rintro ⟨s, hs, rfl⟩
        refine ⟨((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q, ⟨s, hs, rfl⟩, ?_⟩
        cases cf <;> simp [f, similarityMap, map_add, map_mul, conj_ofReal] <;> ring1
    set u' : ℂ := (a' / (‖a'‖ : ℂ)) * (if cf then cJ u else u); have hu' : ‖u'‖ = 1 := by
      dsimp [u']; rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg han.le,
        div_self han.ne', one_mul]
      cases cf <;> simp [hu]
    have mH : a' * (r : ℂ) = ((‖a'‖ * r : ℝ) : ℂ) * (a' / (‖a'‖ : ℂ)) := by
      have hn0 : ((‖a'‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr han.ne'; push_cast; field_simp [hn0]
    let v : ℕ → ℂ := fun k => c + (r : ℂ) * u * exp (2 * ↑rp * I * (k : ℂ) / 5)
    let w : ℕ → ℂ := fun k => f c + ((‖a'‖ * r : ℝ) : ℂ) * u' * exp (2 * ↑rp * I * (k : ℂ) / 5)
    have hfw : ∀ k : ℕ, f (v k) = w (if cf then (5 - k % 5) % 5 else k % 5) := fun k => by
      have dZ : ∀ t : ℕ, exp (2 * ↑rp * I * ((t % 5 : ℕ) : ℂ) / 5) =
          exp (2 * ↑rp * I * (t : ℂ) / 5) := fun t =>
        show root 5 ((t % 5 : ℕ) : ℤ) = root 5 (t : ℤ) from (rt_e
          (by norm_num) _ _).mpr ⟨-(t / 5 : ℤ), by have := mod_add_div t 5; omega⟩
      cases cf
      · dsimp only [f, similarityMap, v, w, u']; simp only [false_eq_true, ↓reduceIte, dZ]
        linear_combination u * exp (2 * ↑rp * I * (k : ℂ) / 5) * mH
      · dsimp only [f, similarityMap, v, w, u']; simp only [↓reduceIte, map_add, map_mul,
          conj_ofReal]
        have hce : cJ (exp (2 * ↑rp * I * (k : ℂ) / 5)) =
            exp (2 * ↑rp * I * (((5 - k % 5) % 5 : ℕ) : ℂ) / 5) := by
          change cJ (root 5 (k : ℤ)) = root 5 (((5 - k % 5) % 5 : ℕ) : ℤ)
          rw [r_cj]; exact (rt_e (by norm_num) _ _).mpr ⟨-((k + 4) / 5 : ℤ), by omega⟩
        rw [hce]; linear_combination cJ u * exp (2 * ↑rp * I * (((5 - k % 5) % 5 : ℕ) : ℂ) / 5) * mH
    refine ⟨f c, u', ‖a'‖ * r, mul_pos han hr, hu', ?_, fun k hk => ?_⟩
    · rw [coe_image, hP, ← Set.image_comp]
      ext z; simp only [Set.mem_image, Function.comp_apply, mem_coe, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨if cf then (5 - k % 5) % 5 else k % 5, by cases cf <;> simp <;>
                                                                               omega, (hfw k).symm⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨if cf then (5 - k) % 5 else k, by cases cf <;> simp <;> omega, ?_⟩
        exact (hfw _).trans (by congr 1; cases cf <;> simp <;> omega)
    · have hk5 := mem_range.mp hk
      cases cf
      · obtain ⟨i, j, hij, hs⟩ := he k hk
        have e1 : w k = f (v k) := by rw [hfw k]; simp [mod_eq_of_lt hk5]
        have e2 : w ((k + 1) % 5) = f (v ((k + 1) % 5)) := by rw [hfw]; simp
        refine ⟨i, j, hij, ?_⟩
        change segment ℝ (w k) (w ((k + 1) % 5)) ⊆ _; rw [e1, e2, ← fA, ← fA]
        exact Set.image_mono hs
      · set k' := (9 - k) % 5
        obtain ⟨i, j, hij, hs⟩ := he k' (mem_range.mpr (mod_lt _ (by norm_num)))
        have e1 : w ((k + 1) % 5) = f (v k') := by
          rw [hfw k']; simp only [↓reduceIte]; congr 1; dsimp [k']; omega
        have e2 : w k = f (v ((k' + 1) % 5)) := by
          rw [hfw ((k' + 1) % 5)]; simp only [↓reduceIte]; congr 1; dsimp [k']; omega
        refine ⟨i, j, hij, ?_⟩
        rw [segment_symm]; change segment ℝ (w ((k + 1) % 5)) (w k) ⊆ _; rw [e1, e2, ← fA, ← fA]
        exact Set.image_mono hs
  set f := similarityMap a b conjFlag
  let finv : ℂ → ℂ := if conjFlag
    then similarityMap (cJ a⁻¹) (-cJ (a⁻¹ * b)) true
    else similarityMap a⁻¹ (-a⁻¹ * b) false
  have dU : ∀ z : ℂ, finv (f z) = z := fun z => by
    cases conjFlag
    · dsimp [f, finv, similarityMap]; field_simp [ha]; ring1
    · dsimp [f, finv, similarityMap]
      have hca : cJ a ≠ 0 := (map_ne_zero_iff (cJ) (cJ).injective).mpr ha
      simp only [map_add, map_mul, map_inv₀, Complex.conj_conj]; field_simp [ha, hca]; ring1
  have fG : ∀ z : ℂ, f (finv z) = z := fun z => by
    cases conjFlag
    · dsimp [f, finv, similarityMap]; field_simp [ha]; ring1
    · dsimp [f, finv, similarityMap]
      have hca : cJ a ≠ 0 := (map_ne_zero_iff (cJ) (cJ).injective).mpr ha
      simp only [map_add, map_mul, map_inv₀, map_neg, Complex.conj_conj]; field_simp [ha, hca];
        ring1
  have nQ : Injective f := fun x y h => by rw [← dU x, h, dU]
  have bM : Set.BijOn (fun P : Finset ℂ => P.image f)
      {P : Finset ℂ | IsBoundedRegularPentagon m P}
      {P : Finset ℂ | IsBoundedRegularPentagonIn m f P} := by
    refine ⟨fun P hP => nN ha conjFlag id hP, fun P1 _ P2 _ h => Finset.ext fun z => by
        have := Finset.ext_iff.mp h (f z); simpa [mem_image, nQ.eq_iff] using this,
      fun Q hQ => ⟨Q.image finv, ?_, ?_⟩⟩
    · have mF : IsBoundedRegularPentagonIn m (fun z => finv (f z)) (Q.image finv) := by
        cases conjFlag
        · simpa [finv] using nN (inv_ne_zero ha) false f hQ
        · have hca : cJ a⁻¹ ≠ 0 := (map_ne_zero_iff (cJ) (cJ).injective).mpr (inv_ne_zero ha)
          simpa [finv] using nN hca true f hQ
      have jA : (fun z => finv (f z)) = id := funext dU; rw [jA] at mF; exact mF
    · ext z; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [fG], fun hz => ⟨finv z, ⟨z, hz, rfl⟩, fG z⟩⟩
  exact (bM.ncard_eq).symm

/-- **Theorem 4 (Exact Closed Form of OEIS A401089).** For every `n ≥ 1`,
the number `a401089 n` of regular pentagons bounded by the sides and diagonals of a regular
`5n`-gon is given by the exact mod-12 quasi-polynomial conjectured by Pietro Tiaraju Giavarina
dos Santos. -/
theorem oeis_a401089 :
    ∀ n : ℕ, 1 ≤ n →
      a401089 n =
        if n % 2 = 1 then n * (3 * n + 1) / 2
        else if n % 6 = 0 then
          if n % 12 = 0 then 4 * n ^ 2 + 45 * n else 4 * n ^ 2 + 25 * n
        else 4 * n ^ 2 := by
  intro n hn
  rw [(support_bijection hn).1, (supportTuple_card hn).2.1]; split_ifs with h1 h6 h12
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩; subst hk
    rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by ring1,
      show (2 * k + 1) * (2 * (3 * k + 2)) = 2 * ((2 * k + 1) * (3 * k + 2)) by ring1,
      Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  · ring1
  · ring1
  · ring1

/-- **Theorem 5 (Three-Family Decomposition, Linear Recurrence,
and Chiral Asymmetry of A401089).** (1) `a401089 n` decomposes additively into concentric (`n *
⌈3n/2⌉`), diameter-anchored (`5n²/2` for `2 ∣ n`), and sporadic (`25n` for `n ≡ 6 (mod 12)`,
`45n` for `12 ∣ n`) regular pentagons; (2) `a401089` satisfies the order-36 linear recurrence
with characteristic polynomial `(1 -
x¹²)³` and period-2 constant 12-step second difference (`432` for odd `n`,
`1152` for even `n`); (3) for every even `n ≥ 6`,
the diameter-anchored tuple `diamTuple (n / 2) 2` is an in-polygon pentagonal support tuple with
no dihedral reflection symmetry. -/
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
  have h2div : ∀ a b : ℕ, b % 2 = 0 → a * (b / 2) = a * b / 2 := fun a b hb => by
    rcases (show 2 ∣ b by omega) with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (by norm_num),
      show a * (2 * q) = 2 * (a * q) by ring1, Nat.mul_div_cancel_left _ (by norm_num)]
  have kA : ∀ n : ℕ, n % 2 = 0 → n * (3 * n / 2) + 5 * n ^ 2 / 2 = 4 * n ^ 2 := by
    intro n hev; rcases (show 2 ∣ n by omega) with ⟨m, rfl⟩
    rw [show 3 * (2 * m) = 2 * (3 * m) by ring1, Nat.mul_div_cancel_left _ (by norm_num),
      show 5 * (2 * m) ^ 2 = 2 * (10 * m ^ 2) by ring1, Nat.mul_div_cancel_left _ (by norm_num)]
    ring1
  have hdec : ∀ n : ℕ, 1 ≤ n → a401089 n = n * ((3 * n + 1) / 2) +
        (if n % 2 = 0 then 5 * n ^ 2 / 2 else 0) +
        (if n % 12 = 0 then 45 * n else if n % 6 = 0 then 25 * n else 0) := by
    intro n hn; rw [oeis_a401089 n hn]
    by_cases hodd : n % 2 = 1
    · have n0 : ¬ n % 2 = 0 := by omega
      have n12 : ¬ n % 12 = 0 := by omega
      have n6 : ¬ n % 6 = 0 := by omega
      simp only [hodd, n12, n6, ↓reduceIte, add_zero]; exact (h2div n (3 * n + 1) (by omega)).symm
    · have hev : n % 2 = 0 := by omega
      have hfl : (3 * n + 1) / 2 = 3 * n / 2 := by omega
      rw [if_neg hodd, if_pos hev, hfl, kA n hev]; split_ifs <;> omega
  have hsd : ∀ n : ℕ, 1 ≤ n → a401089 (n + 24) + a401089 n =
        2 * a401089 (n + 12) + (if n % 2 = 1 then 432 else 1152) := by
    intro n hn
    rw [oeis_a401089 n hn, oeis_a401089 (n + 12) (by omega), oeis_a401089 (n + 24) (by omega)]
    simp only [show (n+12)%2 = n%2 by omega, show (n+24)%2 = n%2 by omega,
      show (n+12)%6 = n%6 by omega, show (n+24)%6 = n%6 by omega,
      show (n+12)%12 = n%12 by omega, show (n+24)%12 = n%12 by omega]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hd : ∀ k, (2 * k + 1) * (3 * (2 * k + 1) + 1) / 2 = (2 * k + 1) * (3 * k + 2) :=
        fun k => by rw [show (2*k+1)*(3*(2*k+1)+1) = 2*((2*k+1)*(3*k+2)) by ring1]; omega
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [hd k, show 2*k+1+12 = 2*(k+6)+1 by ring1, hd, show 2*k+1+24 = 2*(k+12)+1 by ring1, hd]
      ring1
    · simp only [hodd, ↓reduceIte]; split_ifs <;> ring1
  refine ⟨hdec, fun n hn => ⟨hsd n hn, by
    have s1 := hsd n hn; have s2 := hsd (n + 12) (by omega); have : (n + 12) % 2 = n % 2 := by omega
    rw [this, show n + 12 + 24 = n + 36 by omega,
                                            show n + 12 + 12 = n +
      24 by omega] at s2; clear hdec hsd; split_ifs at s1 s2 <;> omega⟩, fun n hn6 hev => ?_⟩
  set m := n / 2; have hm : 3 ≤ m := by omega
  have hnm : n = 2 * m := by omega
  have hsc : (2 : ℤ) ∈ dCan m := by
    simp only [dCan, mem_filter, mem_Icc]; omega
  have bC : IsSupportTuple n (diamTuple m 2) := by
    rw [hnm]; exact diamTuple_valid (by omega) (by omega) (by omega) rfl
      ⟨by omega, by omega, by omega, by omega⟩
  have fH : InPentagonDisk n (diamTuple m 2) := by
    rw [hnm]; exact ((e8 (by omega) hsc).1).mpr ⟨by omega, by omega⟩
  refine ⟨bC, fH, fun k heq => ?_⟩
  have fe := fEe (m := m)
  obtain ⟨v0, v1, v2, v3, v4⟩ : diamTuple m 2 0 = 5 * m ∧ diamTuple m 2 1 = 5 * m - 2 ∧
      diamTuple m 2 2 = 3 * m - 2 ∧ diamTuple m 2 3 = m + 2 ∧ diamTuple m 2 4 = 3 * m + 2 := by
    simp only [dm_e, dRw, cons_val_zero, cons_val_one, Matrix.cons_val, isValue]
    rw [(fe _).2.1 (by omega) (by omega), (fe _).1 (by omega) (by omega),
      (fe _).2.1 (by omega) (by omega), (fe _).1 (by omega) (by omega),
      (fe _).2.1 (by omega) (by omega)]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have e0 := congr_fun heq 0; have e1 := congr_fun heq 1; have e2 := congr_fun heq 2
  dsimp only [shiftTuple] at e0 e1 e2; fin_cases k
  all_goals simp only [zero_eta, mk_one, reduceFinMk, isValue, reduceAdd, neg_zero,
    show (-1 : Fin 5) = 4 from rfl, show (-2 : Fin 5) = 3 from rfl] at e0 e1 e2
  all_goals (rw [v0, v1, v2, v3, v4] at *; omega)

/-- **Theorem 6 (Exact Count of Regular Pentagons Formed by Extended Side and Diagonal Lines).**
For every `n ≥ 1`,
the number of regular pentagons whose five edges lie on the full extended side and diagonal lines
of a regular `5n`-gon is an exact mod-12 quasi-polynomial with leading term `5n²/2` for odd `n`
and `15n²` for even `n`. -/
theorem extendedPentagonCount_eq :
    ∀ n : ℕ, 1 ≤ n →
      extendedPentagonCount n =
        if n % 2 = 1 then n * (5 * n - 1) / 2
        else if n % 6 = 0 then 15 * n ^ 2 + 34 * n
        else if n % 4 = 2 then 15 * n ^ 2 - 16 * n
        else 15 * n ^ 2 - 36 * n := by
  intro n hn
  rw [(support_bijection hn).2.1, (supportTuple_card hn).1]; split_ifs with h1 h6 h4
  · rcases (show 2 ∣ 5 * n - 1 by omega) with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num),
      show n * (2 * q) = 2 * (n * q) by ring1, Nat.mul_div_cancel_left _ (by norm_num)]
  · ring1
  · have : 16 ≤ 15 * n := by omega
    rw [Nat.mul_sub_left_distrib, sq, show n * (15 * n) = 15 * (n * n) by ring1, mul_comm n 16]
  · have : 36 ≤ 15 * n := by omega
    rw [Nat.mul_sub_left_distrib, sq, show n * (15 * n) = 15 * (n * n) by ring1, mul_comm n 36]

/-- **Theorem 7 (Exact Count of Bounded Regular Pentagrams `{5/2}`).** For every `n ≥ 1`,
the number of regular pentagrams `{5/2}` bounded by the sides and diagonals of a regular `5n`-gon
is given by an exact mod-12 quasi-polynomial with zero diameter-anchored contribution and leading
term `n²/2` for all parities. -/
theorem boundedPentagramCount_eq :
    ∀ n : ℕ, 1 ≤ n →
      boundedPentagramCount n =
        if n % 2 = 1 then n * (n + 1) / 2
        else if n % 6 = 0 then
          if n % 12 = 0 then n ^ 2 / 2 + 25 * n else n ^ 2 / 2 + 15 * n
        else n ^ 2 / 2 := by
  intro n hn
  rw [(support_bijection hn).2.2, (supportTuple_card hn).2.2]
  have eR : n % 2 = 0 → n * (n / 2) = n ^ 2 / 2 := fun h => by
    rcases (show 2 ∣ n by omega) with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num),
      show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring1, Nat.mul_div_cancel_left _ (by norm_num)]
    ring1
  split_ifs with h1 h6 h12
  · rcases (show 2 ∣ n + 1 by omega) with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num),
      show n * (2 * q) = 2 * (n * q) by ring1, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [Nat.mul_add, eR (by omega), mul_comm n 25]
  · rw [Nat.mul_add, eR (by omega), mul_comm n 15]
  · exact eR (by omega)

end

end OeisA401089

end
