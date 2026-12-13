import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# The McNew–Setty covering function

A proof of Conjecture 4.4 of McNew and Setty (arXiv:2507.23041v2),
including strictness when both arguments exceed one.

* `r_isGreatest` identifies the optimum even when a system omits some divisors.
* `reciprocal_bound` and `excess` are the two estimates for one modulus.
* `grid_bound` combines them with the Chinese remainder theorem.
* `conjecture_4_4`, `strict_submultiplicative` and `equality_iff` are the results.

N. McNew and J. Setty, On the densities of covering numbers and
abundant numbers, Mathematics of Computation (2026), doi:10.1090/mcom/4209.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical
namespace Covering

/-- All allowed moduli, one per nontrivial divisor. -/
def D (k : ℕ) := k.divisors.erase 1

lemma memD {k d : ℕ} (hk : 0 < k) : d ∈ D k ↔ d ∣ k ∧ 1 < d := by
  rw [D, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨h, hd, -⟩
    have := Nat.pos_of_dvd_of_pos hd hk
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, h⟩
    exact ⟨by omega, hd, hk.ne'⟩

/-- A system is specified by arbitrary representatives R d. -/
def Hit (s : Finset ℕ) (R : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ d ∈ s, x ≡ R d [MOD d]

def count (k : ℕ) (R : ℕ → ℕ) := ((range k).filter (Hit (D k) R)).card

/-- Largest attainable number of covered residues. -/
def r (k : ℕ) : ℕ := Nat.findGreatest (fun j => ∃ R, count k R = j) k

def f (k : ℕ) : ℝ := (r k : ℝ) / k

/-- The function c of McNew and Setty, §4. -/
def c (k : ℕ) : ℝ := 1 + f k

def S (k : ℕ) : ℝ := ∑ d ∈ D k, (1 : ℝ) / d

lemma count_le (k : ℕ) (R : ℕ → ℕ) : count k R ≤ k :=
  (card_filter_le _ _).trans (card_range k).le

lemma attained (k : ℕ) : ∃ R, count k R = r k := by
  unfold r
  exact Nat.findGreatest_spec (P := fun j => ∃ R, count k R = j)
    (count_le k (fun _ => 0)) ⟨(fun _ => 0), rfl⟩

lemma count_le_r (k : ℕ) (R : ℕ → ℕ) : count k R ≤ r k := by
  unfold r
  exact Nat.le_findGreatest (count_le k R) ⟨R, rfl⟩

/-- The same maximum is obtained when some divisors may be omitted.
Each finite set of moduli uses exactly one representative per modulus. -/
theorem r_isGreatest {k : ℕ} (hk : 0 < k) :
    IsGreatest {j : ℕ | ∃ (s : Finset ℕ) (R : ℕ → ℕ),
      (∀ d ∈ s, d ∣ k ∧ 1 < d) ∧ ((range k).filter (Hit s R)).card = j} (r k) := by
  constructor
  · obtain ⟨R, hR⟩ := attained k
    exact ⟨D k, R, fun _ h => (memD hk).mp h, hR⟩
  · rintro j ⟨s, R, hs, rfl⟩
    apply le_trans _ (count_le_r k R)
    apply card_le_card
    intro x hx
    obtain ⟨hxr, d, hd, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxr, d, (memD hk).mpr (hs d hd), he⟩

lemma f_nonneg (k : ℕ) : 0 ≤ f k := by unfold f; positivity
lemma S_nonneg (k : ℕ) : 0 ≤ S k := by unfold S; positivity

lemma f_le_one {k : ℕ} (hk : 0 < k) : f k ≤ 1 := by
  obtain ⟨R, hR⟩ := attained k
  unfold f
  rw [← hR, div_le_iff₀ (by positivity : (0 : ℝ) < k), one_mul]
  exact_mod_cast count_le k R

lemma f_pos {k : ℕ} (hk : 1 < k) : 0 < f k := by
  let R : ℕ → ℕ := fun _ => 0
  have h : 0 < count k R := by
    apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),
      k, (memD (by omega : 0 < k)).mpr ⟨dvd_rfl, hk⟩, Nat.ModEq.refl _⟩⟩
  have hr := h.trans_le (count_le_r k R)
  have : 0 < k := by omega
  unfold f
  positivity

@[simp] lemma c_one : c 1 = 1 := by
  obtain ⟨R, h⟩ := attained 1
  simp [c, f, ← h, count, Hit, D]

/-! ## Uniform finite averages -/
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := if_pos h
@[simp] lemma bit_no {P : Prop} (h : ¬ P) : bit P = 0 := if_neg h
lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_yes hp, bit_yes (h hp)]
  · rw [bit_no hp]; exact bit_nn _
lemma bit_not (P : Prop) : bit (¬P) = 1 - bit P := by
  by_cases hp : P <;> simp [bit, hp]

def av (k : ℕ) (g : ℕ → ℝ) : ℝ := (∑ i ∈ range k, g i) / k

lemma av_mono {k : ℕ} {g h : ℕ → ℝ} (H : ∀ i, g i ≤ h i) : av k g ≤ av k h :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => H i) (by positivity)

lemma av_const {k : ℕ} (hk : 0 < k) (z : ℝ) : av k (fun _ => z) = z := by
  simp only [av, sum_const, card_range, nsmul_eq_mul]
  field_simp

lemma av_add (k : ℕ) (g h : ℕ → ℝ) :
    av k (fun x => g x + h x) = av k g + av k h := by
  simp [av, sum_add_distrib, add_div]

lemma av_sub (k : ℕ) (g h : ℕ → ℝ) :
    av k (fun x => g x - h x) = av k g - av k h := by
  simp [av, sum_sub_distrib, sub_div]

lemma av_scale (k : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    av k (fun x => a * g x) = a * av k g := by
  rw [av, av, ← mul_sum, mul_div_assoc]

lemma av_sum (k : ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    av k (fun x => ∑ d ∈ s, g x d) = ∑ d ∈ s, av k (fun x => g x d) := by
  simp only [av, sum_div]
  rw [sum_comm]

lemma av_swap (k n : ℕ) (g : ℕ → ℕ → ℝ) :
    av k (fun x => av n (g x)) = av n (fun y => av k (fun x => g x y)) := by
  simp only [av, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

lemma av_bit (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    av k (fun x => bit (P x)) = (((range k).filter P).card : ℝ) / k := by
  unfold av
  congr 1
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases H : P i <;> simp [H, bit]

lemma av_hit (k : ℕ) (R : ℕ → ℕ) :
    av k (fun x => bit (Hit (D k) R x)) = (count k R : ℝ) / k := by
  exact av_bit _ _

lemma av_hit_le (k : ℕ) (R : ℕ → ℕ) :
    av k (fun x => bit (Hit (D k) R x)) ≤ f k := by
  rw [av_hit]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_le_r k R) (by positivity)

lemma av_not {k : ℕ} (hk : 0 < k) (P : ℕ → Prop) :
    av k (fun x => bit (¬P x)) = 1 - av k (fun x => bit (P x)) := by
  simp_rw [bit_not]
  rw [av_sub, av_const hk]

lemma av_mod {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) (g : ℕ → ℝ) :
    av k (fun x => g (x % d)) = av d g := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hk
  obtain ⟨j, rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hk
  have aux (l : ℕ) : (∑ x ∈ range (d * l), g (x % d)) = (l : ℝ) * ∑ x ∈ range d, g x := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [av, aux, Nat.cast_mul, av]
  field_simp

lemma av_class {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) (a : ℕ) :
    av k (fun x => bit (x ≡ a [MOD d])) = 1 / (d : ℝ) := by
  change av k (fun x => bit (x % d = a % d)) = _
  rw [av_mod hk hd (fun i => bit (i = a % d)), av]
  congr 1
  have h : a % d ∈ range d := mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hd hk))
  calc
    _ = ∑ x ∈ range d, if x = a % d then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases H : x = a % d <;> simp [bit, H]
    _ = 1 := by rw [sum_ite_eq', if_pos h]

/-! ## A finite substitute for the logarithm estimate

Extend a system one divisor at a time. Averaging over the new class
makes the uncovered proportion at most the product of the miss probabilities.
-/

lemma exists_av_le {d : ℕ} (hd : 0 < d) (g : ℕ → ℝ) : ∃ a, g a ≤ av d g := by
  have h : (∑ a ∈ range d, g a) ≤ ∑ _a ∈ range d, av d g := by
    rw [sum_const, card_range, nsmul_eq_mul, av, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
  obtain ⟨a, -, ha⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hd.ne') h
  exact ⟨a, ha⟩

lemma miss_step {k d : ℕ} (hd : 0 < d) (s : Finset ℕ) (hs : d ∉ s) (R : ℕ → ℕ) :
    ∃ R' : ℕ → ℕ, av k (fun x => bit (¬ Hit (insert d s) R' x)) ≤
      (1 - 1 / (d : ℝ)) * av k (fun x => bit (¬ Hit s R x)) := by
  let G := fun a x : ℕ => bit (¬ Hit s R x) * bit (¬ a ≡ x [MOD d])
  obtain ⟨a, ha⟩ := exists_av_le hd (fun a => av k (G a))
  have he : av d (fun a => av k (G a)) =
      (1 - 1 / (d : ℝ)) * av k (fun x => bit (¬ Hit s R x)) := by
    rw [av_swap, ← av_scale]
    congr 1
    funext x
    dsimp [G]
    rw [av_scale, av_not hd (fun a => a ≡ x [MOD d]), av_class hd (dvd_refl d), mul_comm]
  refine ⟨Function.update R d a, ?_⟩
  rw [← he]
  refine le_trans (av_mono ?_) ha
  intro x
  have iff : Hit (insert d s) (Function.update R d a) x ↔
      Hit s R x ∨ a ≡ x [MOD d] := by
    constructor
    · rintro ⟨i, hi, h⟩
      rcases mem_insert.mp hi with rfl | hi
      · right; rw [Function.update_self] at h; exact h.symm
      · have hi' : i ≠ d := by rintro rfl; contradiction
        rw [Function.update_of_ne hi'] at h
        exact Or.inl ⟨i, hi, h⟩
    · rintro (⟨i, hi, h⟩ | h)
      · have hi' : i ≠ d := by rintro rfl; contradiction
        exact ⟨i, mem_insert_of_mem hi, by rwa [Function.update_of_ne hi']⟩
      · exact ⟨d, mem_insert_self _ _, by rw [Function.update_self]; exact h.symm⟩
  by_cases h : Hit s R x <;> by_cases hh : a ≡ x [MOD d] <;> simp [G, iff, h, hh, bit]

lemma greedy {k : ℕ} (hk : 0 < k) (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    ∃ R : ℕ → ℕ, av k (fun x => bit (¬ Hit s R x)) ≤ ∏ d ∈ s, (1 - 1 / (d : ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp [Hit, bit, av_const hk]
  | @insert d s hd ih =>
    have hd0 := hs d (mem_insert_self _ _)
    obtain ⟨R, hR⟩ := ih (fun e he => hs e (mem_insert_of_mem he))
    obtain ⟨R', hR'⟩ := miss_step (k := k) hd0 s hd R
    have h : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) this |>.trans (by norm_num))
    rw [prod_insert hd]
    exact ⟨R', hR'.trans (mul_le_mul_of_nonneg_left hR h)⟩

/-- For a product P of miss probabilities, S * √P ≤ 1 - P.
The induction uses (1 - r²q²) - q(1 - r²) - r(1 - q²) = (1 - r)(1 - q)(1 - rq). -/
lemma finite_sqrt (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    let P := ∏ d ∈ s, (1 - 1 / (d : ℝ))
    0 ≤ P ∧ P ≤ 1 ∧ (∑ d ∈ s, 1 / (d : ℝ)) * Real.sqrt P ≤ 1 - P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    let t := ∏ i ∈ s, (1 - 1 / (i : ℝ))
    let x := 1 / (d : ℝ)
    let y := 1 - x
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hs d (mem_insert_self _ _)
    have hx : 0 ≤ x := by unfold x; positivity
    have hy : 0 ≤ y := sub_nonneg.mpr (by
      unfold x
      exact (one_div_le_one_div_of_le (by norm_num) hd1).trans (by norm_num))
    have hy1 : y ≤ 1 := sub_le_self _ hx
    obtain ⟨ht, ht1, hi⟩ := ih (fun i h => hs i (mem_insert_of_mem h))
    change 0 ≤ t at ht
    change t ≤ 1 at ht1
    dsimp only
    rw [prod_insert hd, sum_insert hd]
    refine ⟨mul_nonneg hy ht, mul_le_one₀ hy1 ht ht1, ?_⟩
    rw [Real.sqrt_mul hy]
    have hr := Real.sqrt_le_one.mpr ht1
    have hq := Real.sqrt_le_one.mpr hy1
    have haux : (1 - t) * Real.sqrt y + (1 - y) * Real.sqrt t ≤ 1 - y * t := by
      have H := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hq))
        (sub_nonneg.mpr (mul_le_one₀ hr (Real.sqrt_nonneg y) hq))
      ring_nf at H
      rw [Real.sq_sqrt ht, Real.sq_sqrt hy] at H
      linarith only [H]
    have hxq : x * Real.sqrt y ≤ 1 - y := by
      have h := mul_le_of_le_one_right hx hq
      change x * Real.sqrt y ≤ 1 - (1 - x)
      linarith
    change (x + _) * (Real.sqrt y * Real.sqrt t) ≤ 1 - y * t
    apply le_trans _ haux
    linarith only [mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg y),
      mul_le_mul_of_nonneg_right hxq (Real.sqrt_nonneg t)]

lemma reciprocal_bound {k : ℕ} (hk : 0 < k) :
    S k * Real.sqrt (1 - f k) ≤ f k := by
  have hpos : ∀ d ∈ D k, 0 < d :=
    fun _ h => Nat.pos_of_dvd_of_pos ((memD hk).mp h).1 hk
  obtain ⟨R, hR⟩ := greedy hk (D k) hpos
  rw [av_not hk (Hit (D k) R)] at hR
  have h := (sub_le_sub_left (av_hit_le k R) 1).trans hR
  obtain ⟨_, _, hS⟩ := finite_sqrt (D k) hpos
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (S_nonneg k)).trans
    (hS.trans (by linarith))

/-! ## The bound on repeated hits

Translation by a simultaneous solution of the prime congruences
puts every missed residue among the units. We use the divisor sum
of the totient rather than an infinite Euler product.
-/

lemma av_shift {k : ℕ} (hk : 0 < k) (z : ℕ) (g : ℕ → ℝ) :
    av k (fun x => g ((z + x) % k)) = av k g := by
  let j := fun x => (z + x) % k
  have hm : Set.MapsTo j ↑(range k) ↑(range k) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)
  have hi : Set.InjOn j ↑(range k) := by
    intro x hx y hy hxy
    exact (Nat.ModEq.add_left_cancel' z (show z + x ≡ z + y [MOD k] from hxy)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le j hm hi le_rfl
  unfold av
  congr 1
  apply sum_of_injOn j hi hm
  · intro i h h'
    exact (h' (hs h)).elim
  · intro i _
    rfl

lemma av_coprime (k : ℕ) : av k (fun x => bit (k.Coprime x)) = (k.totient : ℝ) / k := by
  rw [av_bit k (Nat.Coprime k), Nat.totient_eq_card_coprime]

lemma miss_totient {k : ℕ} (hk : 0 < k) (R : ℕ → ℕ) :
    1 - av k (fun x => bit (Hit (D k) R x)) ≤ (k.totient : ℝ) / k := by
  obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset R id k.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
    (fun _ hp _ hq hne =>
      (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)
  rw [← av_not hk (Hit (D k) R), ← av_shift hk z, ← av_coprime]
  apply av_mono
  intro x
  apply bit_mono
  intro h
  refine Nat.coprime_of_dvd fun p hp hpk hpx => h ?_
  refine ⟨p, (memD hk).mpr ⟨hpk, hp.one_lt⟩, ?_⟩
  have he : z ≡ R p [MOD p] := hz p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩)
  have hzero := (Nat.modEq_zero_iff_dvd.mpr hpx).add_left z
  rw [add_zero] at hzero
  exact ((Nat.mod_modEq (z + x) k).of_dvd hpk).trans (hzero.trans he)

lemma totient_ratio {k t : ℕ} (hk : 0 < k) (ht : t ∣ k) :
    (k.totient : ℝ) / k ≤ (t.totient : ℝ) / t := by
  rw [← av_coprime, ← av_coprime, ← av_mod hk ht]
  apply av_mono
  intro x
  apply bit_mono
  intro hx
  have h : t.Coprime x := hx.of_dvd_left ht
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact h

lemma totient_sum_bound {k : ℕ} (hk : 0 < k) :
    (k.totient : ℝ) / k * (1 + S k) ≤ 1 := by
  have ht : 1 + S k = ∑ d ∈ k.divisors, 1 / (d : ℝ) := by
    rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr hk.ne')]
    simp [S, D, add_comm]
  rw [ht, mul_sum]
  calc
    _ ≤ ∑ d ∈ k.divisors, ((k / d).totient : ℝ) / k := by
      apply sum_le_sum
      intro d hd
      have hdv := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have ht0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdv) hk
      have H := totient_ratio hk (Nat.div_dvd_of_dvd hdv)
      refine (mul_le_mul_of_nonneg_right H (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))).trans ?_
      have he : ((k / d : ℕ) : ℝ) * d = (k : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdv
      rw [div_mul_div_comm, he, mul_one]
    _ = 1 := by
      rw [← sum_div, ← Nat.cast_sum, Nat.sum_div_divisors k Nat.totient, Nat.sum_totient,
        div_self (by positivity : (k : ℝ) ≠ 0)]

/-- The matching divisors at a point in a fixed system. -/
def matchesAt (k : ℕ) (R : ℕ → ℕ) (x : ℕ) :=
  (D k).filter (fun d => x ≡ R d [MOD d])

lemma matches_nonempty {k : ℕ} {R : ℕ → ℕ} {x : ℕ} :
    (matchesAt k R x).Nonempty ↔ Hit (D k) R x := by
  simp [matchesAt, Hit, Finset.Nonempty]

lemma av_matches {k : ℕ} (hk : 0 < k) (R : ℕ → ℕ) :
    av k (fun x => ((matchesAt k R x).card : ℝ)) = S k := by
  have h (x : ℕ) : ((matchesAt k R x).card : ℝ) = ∑ d ∈ D k, bit (x ≡ R d [MOD d]) := by
    unfold matchesAt
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases hi : x ≡ R i [MOD i] <;> simp [hi, bit]
  simp_rw [h]
  rw [av_sum]
  apply sum_congr rfl
  intro d hd
  exact av_class hk ((memD hk).mp hd).1 _

lemma excess {k : ℕ} (hk : 0 < k) (R : ℕ → ℕ) :
    av k (fun x => ((matchesAt k R x).card : ℝ) - bit (Hit (D k) R x)) ≤ f k * S k := by
  rw [av_sub, av_matches hk]
  have h := (mul_le_mul_of_nonneg_right (miss_totient hk R)
    (add_nonneg zero_le_one (S_nonneg k))).trans (totient_sum_bound hk)
  linarith only [h, mul_le_mul_of_nonneg_right (av_hit_le k R) (S_nonneg k)]

/-! ## Passing to a rectangular grid -/

/-- The average on the product modulus is a uniform average of row averages. -/
lemma av_grid {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (g : ℕ → ℕ → ℝ) :
    av (m * n) (fun z => g (z % n) (z % m)) = av n (fun y => av m (g y)) := by
  have h : (∑ z ∈ range (m * n), g (z % n) (z % m)) =
      ∑ p ∈ range n ×ˢ range m, g p.1 p.2 := by
    refine sum_bij (fun z _ => (z % n, z % m)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt z hn), mem_range.mpr (Nat.mod_lt z hm)⟩
    · intro z hz w hw hzw
      have h1 : z ≡ w [MOD m] := congrArg Prod.snd hzw
      have h2 : z ≡ w [MOD n] := congrArg Prod.fst hzw
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1, h2⟩).eq_of_lt_of_lt
        (mem_range.mp hz) (mem_range.mp hw)
    · rintro ⟨y, x⟩ hp
      obtain ⟨hy, hx⟩ := mem_product.mp hp
      obtain ⟨z, hz, hz'⟩ : ∃ z, z < m * n ∧ (z ≡ x [MOD m] ∧ z ≡ y [MOD n]) :=
        ⟨_, Nat.chineseRemainder_lt_mul hc x y hm.ne' hn.ne', (Nat.chineseRemainder hc x y).property⟩
      exact ⟨z, mem_range.mpr hz, Prod.ext
        ((show z % n = y % n from hz'.2).trans (Nat.mod_eq_of_lt (mem_range.mp hy)))
        ((show z % m = x % m from hz'.1).trans (Nat.mod_eq_of_lt (mem_range.mp hx)))⟩
  simp only [av, ← sum_div, div_div, Nat.cast_mul, h, sum_product]

/-- The representative for modulus d * e, as a function of e. -/
def sectionR (R : ℕ → ℕ) (d e : ℕ) := R (d * e)

/-- A row can be hit by a pure n-class, a pure m-class, or a mixed class. -/
def GridHit (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) : Prop :=
  Hit (D n) R y ∨ Hit (D m) R x ∨
    ∃ d ∈ D m, ∃ e ∈ matchesAt n (sectionR R d) y, x ≡ R (d * e) [MOD d]

lemma hit_to_grid {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (R : ℕ → ℕ) (z : ℕ)
    (h : Hit (D (m * n)) R z) : GridHit m n R (z % n) (z % m) := by
  obtain ⟨t, ht, hz⟩ := h
  obtain ⟨htd, ht1⟩ := (memD (Nat.mul_pos hm hn)).mp ht
  obtain ⟨d, e, hd, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul htd
  have hx := ((Nat.mod_modEq z m).of_dvd hd).trans (hz.of_dvd (Nat.dvd_mul_right d e))
  have hy := ((Nat.mod_modEq z n).of_dvd he).trans (hz.of_dvd (Nat.dvd_mul_left e d))
  have hd0 := Nat.pos_of_dvd_of_pos hd hm
  have he0 := Nat.pos_of_dvd_of_pos he hn
  by_cases hd1 : d = 1
  · rw [hd1, one_mul] at hy ht1
    exact Or.inl ⟨e, (memD hn).mpr ⟨he, ht1⟩, hy⟩
  by_cases he1 : e = 1
  · rw [he1, mul_one] at hx
    exact Or.inr (Or.inl ⟨d, (memD hm).mpr ⟨hd, by omega⟩, hx⟩)
  exact Or.inr (Or.inr ⟨d, (memD hm).mpr ⟨hd, by omega⟩,
    e, mem_filter.mpr ⟨(memD hn).mpr ⟨he, by omega⟩, hy⟩, hx⟩)

/-! ## Retaining a single class per modulus in a row -/

/-- Use 1 as a sentinel if no mixed class is active. Then R (d * 1) is the pure class. -/
def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then h.choose else 1

lemma pick_mem {s : Finset ℕ} (h : s.Nonempty) : pick s ∈ s := by
  rw [pick, dif_pos h]
  exact h.choose_spec

def retained (n : ℕ) (R : ℕ → ℕ) (y d : ℕ) :=
  R (d * pick (matchesAt n (sectionR R d) y))

def discarded (n : ℕ) (R : ℕ → ℕ) (y d : ℕ) :=
  let s := matchesAt n (sectionR R d) y
  s.erase (pick s)

lemma discarded_card (n : ℕ) (R : ℕ → ℕ) (y d : ℕ) :
    ((discarded n R y d).card : ℝ) =
    ((matchesAt n (sectionR R d) y).card : ℝ) - bit (Hit (D n) (sectionR R d) y) := by
  unfold discarded
  dsimp only
  rw [← matches_nonempty]
  generalize matchesAt n (sectionR R d) y = s
  by_cases h : s.Nonempty
  · rw [card_erase_of_mem (pick_mem h), Nat.cast_sub (one_le_card.mpr h), Nat.cast_one, bit_yes h]
  · rw [erase_eq_of_notMem (fun he => h ⟨_, he⟩), bit_no h, sub_zero]

/-- A displaced point was covered by the pure x-classes and is no longer covered
by the retained system. -/
def displaced (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) :=
  bit (Hit (D m) R x ∧ ¬ Hit (D m) (retained n R y) x)

/-- Fixing x avoids having to construct a disjoint partition.
Any one witness d for x must be displaced for this point to be lost. -/
lemma displaced_bound {m n : ℕ} (R : ℕ → ℕ) (x : ℕ) :
    av n (fun y => displaced m n R y x) ≤ bit (Hit (D m) R x) * f n := by
  by_cases hx : Hit (D m) R x
  · rw [bit_yes hx, one_mul]
    obtain ⟨d, hd, hxd⟩ := hx
    refine le_trans (av_mono ?_) (av_hit_le n (sectionR R d))
    intro y
    apply bit_mono
    rintro ⟨-, h⟩
    by_contra hno
    have he : ¬ (matchesAt n (sectionR R d) y).Nonempty :=
      fun H => hno (matches_nonempty.mp H)
    apply h
    exact ⟨d, hd, by rwa [retained, pick, dif_neg he, mul_one]⟩
  · simp [av, displaced, hx, bit]

lemma displaced_total (m n : ℕ) (R : ℕ → ℕ) :
    av n (fun y => av m (displaced m n R y)) ≤ f m * f n := by
  rw [av_swap, mul_comm (f m)]
  refine le_trans (av_mono (h := fun x => f n * bit (Hit (D m) R x)) ?_) ?_
  · intro x
    dsimp only
    rw [mul_comm]
    exact displaced_bound R x
  · rw [av_scale]
    exact mul_le_mul_of_nonneg_left (av_hit_le m R) (f_nonneg n)

/-! ## The cost of discarded classes -/

def extra (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) : ℝ :=
  ∑ d ∈ D m, ∑ e ∈ discarded n R y d, bit (x ≡ R (d * e) [MOD d])

lemma extra_nn (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) : 0 ≤ extra m n R y x :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => bit_nn _))

lemma extra_ge {m n : ℕ} {R : ℕ → ℕ} {y x d e : ℕ} (hd : d ∈ D m)
    (he : e ∈ discarded n R y d) (hx : x ≡ R (d * e) [MOD d]) :
    1 ≤ extra m n R y x := by
  unfold extra
  refine le_trans ?_ (single_le_sum
    (fun i _ => sum_nonneg (fun j _ => bit_nn (x ≡ R (i * j) [MOD i]))) hd)
  refine le_trans ?_ (single_le_sum (fun j _ => bit_nn (x ≡ R (d * j) [MOD d])) he)
  exact (bit_yes hx).ge

lemma extra_row {m : ℕ} (hm : 0 < m) (n : ℕ) (R : ℕ → ℕ) (y : ℕ) :
    av m (extra m n R y) =
      ∑ d ∈ D m, (1 / (d : ℝ)) * ((discarded n R y d).card : ℝ) := by
  unfold extra
  rw [av_sum]
  apply sum_congr rfl
  intro d hd
  rw [av_sum]
  simp_rw [av_class hm ((memD hm).mp hd).1]
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma extra_total {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (R : ℕ → ℕ) :
    av n (fun y => av m (extra m n R y)) ≤ S m * (f n * S n) := by
  simp_rw [extra_row hm]
  rw [av_sum, S, sum_mul]
  apply sum_le_sum
  intro d _
  rw [av_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [discarded_card]
  exact excess hn (sectionR R d)

/-- The retained system plus whole rows from the pure n-classes. -/
def core (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) :=
  bit (Hit (D n) R y ∨ Hit (D m) (retained n R y) x)

lemma core_total {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (R : ℕ → ℕ) :
    av n (fun y => av m (core m n R y)) ≤ f m + (1 - f m) * f n := by
  have H (y : ℕ) : av m (core m n R y) ≤ f m + (1 - f m) * bit (Hit (D n) R y) := by
    unfold core
    by_cases hy : Hit (D n) R y
    · simp [hy, bit, av_const hm]
    · rw [bit_no hy, mul_zero, add_zero]
      simpa [hy] using av_hit_le m (retained n R y)
  refine (av_mono H).trans ?_
  rw [av_add, av_const hn, av_scale]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (av_hit_le n R)
    (sub_nonneg.mpr (f_le_one hm))) _

/-- Every covered point is accounted for, with no assumption of independence. -/
lemma account (m n : ℕ) (R : ℕ → ℕ) (y x : ℕ) :
    bit (GridHit m n R y x) ≤ core m n R y x + displaced m n R y x + extra m n R y x := by
  have hc : 0 ≤ core m n R y x := bit_nn _
  have hd : 0 ≤ displaced m n R y x := bit_nn _
  have he := extra_nn m n R y x
  by_cases hg : GridHit m n R y x
  case neg =>
    rw [bit_no hg]
    exact add_nonneg (add_nonneg hc hd) he
  rw [bit_yes hg]
  by_cases h : Hit (D n) R y ∨ Hit (D m) (retained n R y) x
  · have heq : core m n R y x = 1 := bit_yes h
    linarith only [heq, hd, he]
  rcases hg with hy | hx | ⟨d, hdm, e, hem, hxe⟩
  · exact (h (Or.inl hy)).elim
  · have heq : displaced m n R y x = 1 := bit_yes ⟨hx, fun hk => h (Or.inr hk)⟩
    linarith only [hc, heq, he]
  · have hne : e ≠ pick (matchesAt n (sectionR R d) y) := by
      intro heq
      rw [heq] at hxe
      exact h (Or.inr ⟨d, hdm, hxe⟩)
    have hdis : e ∈ discarded n R y d := mem_erase.mpr ⟨hne, hem⟩
    linarith only [hc, hd, extra_ge hdm hdis hxe]

/-- The main combinatorial estimate; the roles of m and n may be exchanged. -/
theorem grid_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    f (m * n) ≤ f m + f n + f n * S m * S n := by
  obtain ⟨R, hR⟩ := attained (m * n)
  have heq : f (m * n) = av (m * n) (fun z => bit (Hit (D (m * n)) R z)) := by
    rw [av_hit, hR, f]
  rw [heq]
  let g := fun y x => bit (GridHit m n R y x)
  have hg : av (m * n) (fun z => bit (Hit (D (m * n)) R z)) ≤
      av (m * n) (fun z => g (z % n) (z % m)) :=
    av_mono (fun z => bit_mono (hit_to_grid hm hn R z))
  rw [av_grid hm hn hc g] at hg
  refine hg.trans ((av_mono (fun y => av_mono (account m n R y))).trans ?_)
  simp_rw [av_add]
  linarith only [core_total hm hn R, displaced_total m n R, extra_total hm hn R]

/-! ## Strictness and the equality cases -/

lemma strict_ordered {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (hord : f n ≤ f m) : c (m * n) < c m * c n := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have ha := f_pos hm
  have hb := f_pos hn
  unfold c
  by_cases h : f m + f n < 1
  · have hprod : (f n)^2 < (1 - f m) * (1 - f n) := by
      linarith only [h, mul_le_mul_of_nonneg_right hord hb.le]
    have hroot := Real.sqrt_lt_sqrt (sq_nonneg (f n)) hprod
    rw [Real.sqrt_sq hb.le, Real.sqrt_mul (sub_nonneg.mpr (f_le_one hm0))] at hroot
    have hsmall : S m * S n < f m := by
      have hr := mul_le_mul (reciprocal_bound hm0) (reciprocal_bound hn0)
        (mul_nonneg (S_nonneg n) (Real.sqrt_nonneg _)) ha.le
      by_contra! hf
      have hlt := mul_lt_mul_of_pos_left hroot ha
      have hle := mul_le_mul_of_nonneg_right hf
        (mul_nonneg (Real.sqrt_nonneg (1 - f m)) (Real.sqrt_nonneg (1 - f n)))
      linarith only [hr, hlt, hle]
    linarith only [grid_bound hm0 hn0 hc, mul_lt_mul_of_pos_left hsmall hb]
  · linarith only [h, f_le_one (Nat.mul_pos hm0 hn0), mul_pos ha hb]

/-- Strict submultiplicativity for coprime arguments greater than one. -/
theorem strict_submultiplicative {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hc : m.Coprime n) : c (m * n) < c m * c n := by
  rcases le_total (f n) (f m) with h | h
  · exact strict_ordered hm hn hc h
  · rw [Nat.mul_comm, mul_comm (c m)]
    exact strict_ordered hn hm hc.symm h

/-- McNew and Setty, Conjecture 4.4. -/
theorem conjecture_4_4 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) : c (m * n) ≤ c m * c n := by
  by_cases h : m = 1
  · simp [h]
  by_cases h' : n = 1
  · simp [h']
  exact (strict_submultiplicative (by omega) (by omega) hc).le

/-- All equality cases of Conjecture 4.4. -/
theorem equality_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    c (m * n) = c m * c n ↔ m = 1 ∨ n = 1 := by
  constructor
  · intro he
    by_contra! h
    exact (strict_submultiplicative (by omega) (by omega) hc).ne he
  · rintro (rfl | rfl) <;> simp

/-- The strict inequality with denominators cleared, entirely over natural numbers. -/
theorem strict_count {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n) :
    r (m * n) < m * r n + n * r m + r m * r n := by
  have H := strict_submultiplicative hm hn hc
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  unfold c f at H
  rw [Nat.cast_mul] at H
  field_simp at H
  have h : (r (m * n) : ℝ) < (m : ℝ) * r n + (n : ℝ) * r m + (r m : ℝ) * r n := by
    linarith only [H]
  exact_mod_cast h

end Covering
end

#print axioms Covering.conjecture_4_4
#print axioms Covering.strict_submultiplicative
#print axioms Covering.equality_iff
#print axioms Covering.r_isGreatest
#print axioms Covering.strict_count
