/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos864Sqrt2Lean.Defs

/-!
# Erdős Problem 864: the upper bound `|A| ≤ (√2 + o(1)) √N`

Let `A ⊆ {1, …, N}` have at most one repeated sum (`Erdos864.HasAtMostOneRepeatedSum`).
Erdős and Freud show `|A| ≥ (2/√3 + o(1)) √N` can occur and ask whether this is sharp. The upper
bound `(√2 + o(1)) √N` proved here is due to D. Weisenberg (comment on erdosproblems.com/864,
11 August 2025): if `k` is the repeated sum, then `{a ∈ A | 2a ≤ k}` and `{a ∈ A | 2a > k}` are
Sidon sets, so `|A| ≤ h(⌊k/2⌋) + h(N - ⌊k/2⌋) ≤ (√2 + o(1)) √N` with `h` the largest size of a
Sidon set in an interval.

The Sidon bound used is Lindström's, proved here in the form
`|A| ≤ (m+1)/2 + √((1 + 1/m) D)` for every `m ≥ 1` and every Sidon set of diameter `≤ D`.
`Sidon` below has the same body as `IsSidon` in formal-conjectures
(`FormalConjecturesForMathlib/Combinatorics/Basic.lean`), specialised to `ℕ`.
-/

@[expose] public section

open Finset Erdos864

namespace Erdos864Sqrt2Proof

/-- A Sidon set: all pairwise sums are distinct up to order. -/
def Sidon (A : Set ℕ) : Prop := ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/- ### Two distinct representations force a repeated sum -/

/-- If `a + b = c + d` with `{a, b} ≠ {c, d}` as unordered pairs, then `a + b` has more than one
representation. -/
lemma one_lt_card_sumRepresentations {A : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (h : a + b = c + d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    1 < #(sumRepresentations A (a + b)) := by
  refine Finset.one_lt_card.2 ⟨(min a b, max a b), ?_, (min c d, max c d), ?_, ?_⟩
  · simp only [sumRepresentations, mem_filter, mem_product]
    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
    · rcases le_total a b with h' | h' <;> simp [h', ha, hb]
    · rcases le_total a b with h' | h' <;> simp [h', ha, hb]
  · simp only [sumRepresentations, mem_filter, mem_product]
    refine ⟨⟨?_, ?_⟩, min_le_max, by omega⟩
    · rcases le_total c d with h' | h' <;> simp [h', hc, hd]
    · rcases le_total c d with h' | h' <;> simp [h', hc, hd]
  · intro heq
    simp only [Prod.mk.injEq] at heq
    omega

/-- A set with no repeated sum at all is Sidon. -/
lemma isSidon_of_forall {A : Finset ℕ}
    (h : ∀ n, ¬ 1 < #(sumRepresentations A n)) : Sidon (A : Set ℕ) := by
  intro a ha b hb c hc d hd habcd
  by_contra hne
  exact h _ (one_lt_card_sumRepresentations ha hc hb hd habcd hne)

/-- The two halves. If `k` is the repeated sum, `{a ∈ A | 2a ≤ k}` and `{a ∈ A | ¬ 2a ≤ k}` are
both Sidon (Weisenberg's observation). -/
lemma exists_split {A : Finset ℕ} (hA : HasAtMostOneRepeatedSum A) (h1 : ∀ a ∈ A, 1 ≤ a) :
    ∃ k : ℕ, Sidon (({a ∈ A | 2 * a ≤ k} : Finset ℕ) : Set ℕ) ∧
      Sidon (({a ∈ A | ¬ 2 * a ≤ k} : Finset ℕ) : Set ℕ) := by
  by_cases hex : ∃ n, 1 < #(sumRepresentations A n)
  · obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_, ?_⟩
    · intro a ha b hb c hc d hd habcd
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb hc hd
      by_contra hne
      have h2 := one_lt_card_sumRepresentations ha.1 hc.1 hb.1 hd.1 habcd hne
      have := hA _ _ h2 hk
      omega
    · intro a ha b hb c hc d hd habcd
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb hc hd
      by_contra hne
      have h2 := one_lt_card_sumRepresentations ha.1 hc.1 hb.1 hd.1 habcd hne
      have := hA _ _ h2 hk
      omega
  · push Not at hex
    refine ⟨0, ?_, ?_⟩
    · have : ({a ∈ A | 2 * a ≤ 0} : Finset ℕ) = ∅ := by
        ext a; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ha; have := h1 a ha; omega
      rw [this]; simp [Sidon]
    · have : ({a ∈ A | ¬ 2 * a ≤ 0} : Finset ℕ) = A := by
        ext a; simp only [mem_filter, and_iff_left_iff_imp]
        intro ha; have := h1 a ha; omega
      rw [this]
      exact isSidon_of_forall fun n hn => absurd hn (not_lt.2 (hex n))

/- ### Lindström's bound for Sidon sets -/

/-- Gauss: `2 ∑_{n < c} (1 + n) = c (c + 1)`. -/
lemma gauss (c : ℕ) : 2 * ∑ n ∈ range c, ((1 : ℤ) + n) = c * (c + 1) := by
  induction c with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The sum of `c` distinct integers that are all `≥ 1` is at least `c (c + 1) / 2`. -/
lemma card_mul_card_add_one_le {T : Finset ℤ} (hT : ∀ x ∈ T, 1 ≤ x) :
    (#T : ℤ) * (#T + 1) ≤ 2 * ∑ x ∈ T, x := by
  have h := Finset.sum_range_le_sum hT
  have h2 := gauss #T
  linarith

/-- Lindström's counting, in integer form. Let `A` be a Sidon set of naturals with
`a ≤ b + D` for all `a, b ∈ A`, let `s = |A|` and `m ≥ 0`. Then with `Y = 2 m s - m (m + 1)`,
if `Y ≥ 0` then `Y (Y + 2) ≤ 4 m (m + 1) D`.

Proof: list `A` increasingly as `a₀ < a₁ < ⋯`; the differences `a_{i+r+1} - a_i` with
`r < m`, `i + r + 1 < s` are `c ≥ Y / 2` distinct positive integers (Sidon), and for each `r` their
sum over `i` is at most `(r + 1) D`; so `c (c + 1) ≤ m (m + 1) D`. -/
lemma lindstrom_core (A : Finset ℕ) (hS : Sidon (A : Set ℕ)) (D : ℕ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≤ b + D) (m : ℕ) :
    0 ≤ (2 * m * #A - m * (m + 1) : ℤ) →
      (2 * m * #A - m * (m + 1) : ℤ) * (2 * m * #A - m * (m + 1) + 2)
        ≤ 4 * m * (m + 1) * D := by
  intro hY
  rcases Nat.eq_zero_or_pos #A with hs0 | hspos
  · rw [hs0] at hY ⊢
    push_cast at hY ⊢
    have hm0 : (0 : ℤ) ≤ m := by positivity
    have hm1 : (m : ℤ) * (m + 1) ≤ 0 := by linarith
    have hm : (m : ℤ) = 0 := by nlinarith
    rw [hm]; norm_num
  set s := #A with hs
  -- the increasing enumeration, extended by its last value
  let f : Fin s ↪o ℕ := A.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun j => f ⟨min j (s - 1), by omega⟩
  have hg_mem : ∀ j, g j ∈ A := fun j => A.orderEmbOfFin_mem rfl _
  have hg_lt : ∀ i j, i < j → j < s → g i < g j := by
    intro i j hij hj
    apply f.strictMono
    show (⟨min i (s - 1), _⟩ : Fin s) < ⟨min j (s - 1), _⟩
    rw [Fin.mk_lt_mk]; omega
  have hg_mono : Monotone g := by
    intro i j hij
    apply f.monotone
    show (⟨min i (s - 1), _⟩ : Fin s) ≤ ⟨min j (s - 1), _⟩
    rw [Fin.mk_le_mk]; omega
  have hg_inj : ∀ i j, i < s → j < s → g i = g j → i = j := by
    intro i j hi hj hij
    have := f.injective hij
    rw [Fin.mk.injEq] at this
    omega
  have hg_top : ∀ j, s - 1 ≤ j → g j = g (s - 1) := by
    intro j hj
    show f ⟨min j (s - 1), _⟩ = f ⟨min (s - 1) (s - 1), _⟩
    congr 1
    rw [Fin.mk.injEq]; omega
  have hg_diam : ∀ i j, g i ≤ g j + D := fun i j => hA _ (hg_mem i) _ (hg_mem j)
  let F : ℕ → ℤ := fun j => (g j : ℤ)
  have hF_mono : Monotone F := fun i j h => by
    show ((g i : ℕ) : ℤ) ≤ ((g j : ℕ) : ℤ); exact_mod_cast hg_mono h
  -- the index set and the difference map
  let I : Finset (Σ _ : ℕ, ℕ) := (range m).sigma fun r => range (s - r - 1)
  let φ : (Σ _ : ℕ, ℕ) → ℤ := fun p => F (p.2 + p.1 + 1) - F p.2
  have hI_mem : ∀ p ∈ I, p.1 < m ∧ p.2 + p.1 + 1 < s := by
    intro p hp
    simp only [I, mem_sigma, mem_range] at hp
    omega
  have hφ_pos : ∀ p ∈ I, 1 ≤ φ p := by
    intro p hp
    obtain ⟨-, h2⟩ := hI_mem p hp
    have := hg_lt p.2 (p.2 + p.1 + 1) (by omega) h2
    simp only [φ, F]
    omega
  have hφ_inj : Set.InjOn φ (I : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq hpq
    obtain ⟨-, hp2⟩ := hI_mem p hp
    obtain ⟨-, hq2⟩ := hI_mem q hq
    simp only [φ, F] at hpq
    have hsum : g (p.2 + p.1 + 1) + g q.2 = g (q.2 + q.1 + 1) + g p.2 := by omega
    rcases hS _ (hg_mem _) _ (hg_mem _) _ (hg_mem _) _ (hg_mem _) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := hg_inj _ _ hp2 hq2 h1
      have e2 := hg_inj _ _ (by omega) (by omega) h2
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at e1 e2 ⊢
      obtain rfl : p2 = q2 := e2.symm
      obtain rfl : p1 = q1 := by omega
      rfl
    · have := hg_lt p.2 (p.2 + p.1 + 1) (by omega) hp2
      omega
  -- number of indices
  have hI_card : (2 * m * s - m * (m + 1) : ℤ) ≤ 2 * #I := by
    simp only [I, card_sigma, card_range]
    push_cast
    have : ∀ r ∈ range m, (s : ℤ) - r - 1 ≤ ((s - r - 1 : ℕ) : ℤ) := by
      intro r _; omega
    have h1 := Finset.sum_le_sum this
    have h2 : ∑ r ∈ range m, ((s : ℤ) - r - 1) = m * s - ∑ r ∈ range m, ((1 : ℤ) + r) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range]
      ring
    have h3 := gauss m
    linarith
  -- lower bound for the sum of the differences
  have hsum_lower : (#I : ℤ) * (#I + 1) ≤ 2 * ∑ p ∈ I, φ p := by
    have hT : ∀ x ∈ I.image φ, 1 ≤ x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact hφ_pos p hp
    have := card_mul_card_add_one_le hT
    rwa [card_image_of_injOn hφ_inj, sum_image hφ_inj] at this
  -- upper bound for the sum of the differences
  have hrow : ∀ q : ℕ, ∑ i ∈ range s, (F (i + q) - F i) ≤ q * D := by
    intro q
    rw [sum_sub_distrib]
    have e1 : ∑ i ∈ range s, F (i + q) = ∑ k ∈ Ico q (q + s), F k := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun i _ => by rw [add_comm]
    have e2 := Finset.sum_range_add_sum_Ico F (show q ≤ q + s by omega)
    have e3 := Finset.sum_range_add_sum_Ico F (show s ≤ q + s by omega)
    have e4 : ∑ k ∈ Ico s (q + s), F k = q * F (s - 1) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
      rw [Finset.sum_congr rfl fun k _ => show F (s + k) = F (s - 1) by
        simp only [F]; rw [hg_top (s + k) (by omega)]]
      simp
    have e5 : (q : ℤ) * F 0 ≤ ∑ k ∈ range q, F k := by
      have := Finset.card_nsmul_le_sum (range q) F (F 0) fun k _ => hF_mono (Nat.zero_le k)
      simpa using this
    have e6 : F (s - 1) ≤ F 0 + D := by
      simp only [F]; exact_mod_cast hg_diam (s - 1) 0
    have hq : (0 : ℤ) ≤ q := by positivity
    nlinarith
  have hsum_upper : 2 * ∑ p ∈ I, φ p ≤ m * (m + 1) * D := by
    have hsub : I ⊆ (range m).sigma fun _ => range s := by
      intro p hp
      obtain ⟨h1, h2⟩ := hI_mem p hp
      simp only [mem_sigma, mem_range]
      exact ⟨h1, by omega⟩
    have hnn : ∀ p ∈ (range m).sigma fun _ => range s, p ∉ I → 0 ≤ φ p := by
      intro p _ _
      simp only [φ]
      have := hF_mono (show p.2 ≤ p.2 + p.1 + 1 by omega)
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have hfull : ∑ p ∈ (range m).sigma (fun _ => range s), φ p
        = ∑ r ∈ range m, ∑ i ∈ range s, φ ⟨r, i⟩ := Finset.sum_sigma _ _ _
    rw [hfull] at h1
    have h2 : ∀ r ∈ range m, ∑ i ∈ range s, φ ⟨r, i⟩ ≤ (r + 1) * D := by
      intro r _
      have := hrow (r + 1)
      simp only [φ]
      push_cast at this ⊢
      convert this using 2
    have h3 := Finset.sum_le_sum h2
    have h4 : ∑ r ∈ range m, ((r : ℤ) + 1) * D = (∑ r ∈ range m, ((1 : ℤ) + r)) * D := by
      rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
    have h5 := gauss m
    have h6 : (∑ r ∈ range m, ((1 : ℤ) + r)) * D * 2 = m * (m + 1) * D := by rw [← h5]; ring
    linarith
  -- assemble
  have hc : (0 : ℤ) ≤ #I := by positivity
  nlinarith

/-- Lindström's bound, real form: a Sidon set of diameter `≤ D` has at most
`(m + 1) / 2 + √((m + 1) / m · D)` elements, for every `m ≥ 1`. -/
lemma lindstrom_real (A : Finset ℕ) (hS : Sidon (A : Set ℕ)) (D : ℕ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≤ b + D) (m : ℕ) (hm : 0 < m) :
    (#A : ℝ) ≤ ((m : ℝ) + 1) / 2 + Real.sqrt (((m : ℝ) + 1) / m * D) := by
  have h := lindstrom_core A hS D hA m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 ≤ Real.sqrt (((m : ℝ) + 1) / m * D) := Real.sqrt_nonneg _
  have key : 2 * (m : ℝ) * #A ≤ 2 * m * (((m : ℝ) + 1) / 2 + Real.sqrt (((m : ℝ) + 1) / m * D)) := by
    by_cases hY0 : 0 ≤ (2 * m * #A - m * (m + 1) : ℤ)
    · have h1 := h hY0
      have h1' : ((2 * m * #A - m * (m + 1) : ℤ) : ℝ) * ((2 * m * #A - m * (m + 1) : ℤ) + 2)
          ≤ 4 * m * (m + 1) * D := by exact_mod_cast h1
      have hY0' : (0 : ℝ) ≤ ((2 * m * #A - m * (m + 1) : ℤ) : ℝ) := by exact_mod_cast hY0
      have h2 : ((2 * m * #A - m * (m + 1) : ℤ) : ℝ) ^ 2 ≤ 4 * m * (m + 1) * D := by nlinarith
      have h3 := le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
      have h4 : Real.sqrt (4 * m * (m + 1) * D) = 2 * m * Real.sqrt (((m : ℝ) + 1) / m * D) := by
        rw [show (4 : ℝ) * m * (m + 1) * D = (2 * m) ^ 2 * (((m : ℝ) + 1) / m * D) by
          field_simp; ring]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [h4] at h3
      push_cast at h3
      nlinarith
    · push Not at hY0
      have : ((2 * m * #A - m * (m + 1) : ℤ) : ℝ) < 0 := by exact_mod_cast hY0
      push_cast at this
      nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

/- ### The `√2` bound -/

/-- `√a + √b ≤ √(2 (a + b))`. -/
lemma sqrt_add_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- `√((m + 1) / m) ≤ 1 + 1 / (2 m)`. -/
lemma sqrt_ratio_le {m : ℝ} (hm : 0 < m) : Real.sqrt ((m + 1) / m) ≤ 1 + 1 / (2 * m) := by
  rw [Real.sqrt_le_left (by positivity)]
  rw [div_le_iff₀ hm]
  field_simp
  ring_nf
  nlinarith [sq_nonneg m, mul_pos hm hm]

/-- **Erdős problem 864, upper bound `√2`.** Every `A ⊆ {1, …, N}` with at most one repeated sum
has `|A| ≤ (√2 + o(1)) √N`. (Weisenberg's argument, with Lindström's bound proved above.) -/
theorem erdos_864_upper_sqrt_two' :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ A ⊆ Finset.Icc 1 N,
      HasAtMostOneRepeatedSum A →
        (#A : ℝ) ≤ (1 + ε) * Real.sqrt 2 * Real.sqrt (N : ℝ) := by
  intro ε hε
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs2' : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set T : ℝ := max 1 (4 / (ε * Real.sqrt 2)) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT4 : 4 ≤ ε * Real.sqrt 2 * T := by
    have : 4 / (ε * Real.sqrt 2) ≤ T := le_max_right _ _
    have hpos : 0 < ε * Real.sqrt 2 := by positivity
    rw [div_le_iff₀ hpos] at this
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨⌈T ^ 4⌉₊, fun N hN A hA hrep => ?_⟩
  -- `t = N^{1/4} ≥ T`
  have hNT : T ^ 4 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  set t : ℝ := Real.sqrt (Real.sqrt (N : ℝ)) with ht
  have hsqrtN : Real.sqrt (N : ℝ) = t ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htT : T ≤ t := by
    have h1 : Real.sqrt (T ^ 4) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNT
    rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have ht1 : 1 ≤ t := le_trans hT1 htT
  -- the parameter `m`
  set m : ℕ := ⌊t⌋₊ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  have hmr : (m : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
  have htm : t ≤ m := by rw [hmr]; exact (Nat.lt_floor_add_one t).le
  have hmt : (m : ℝ) ≤ t + 1 := by rw [hmr]; linarith [Nat.floor_le ht0]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  -- the split
  have h1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.1 (hA ha)).1
  have hN' : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.1 (hA ha)).2
  obtain ⟨k, hL, hU⟩ := exists_split hrep h1
  set L : Finset ℕ := {a ∈ A | 2 * a ≤ k} with hLdef
  set U : Finset ℕ := {a ∈ A | ¬ 2 * a ≤ k} with hUdef
  have hcard : #L + #U = #A := Finset.card_filter_add_card_filter_not _
  set DL : ℕ := min (k / 2) N with hDL
  set DU : ℕ := N - min (k / 2) N with hDU
  have hDsum : DL + DU = N := by omega
  have hAL : ∀ a ∈ L, ∀ b ∈ L, a ≤ b + DL := by
    intro a ha b hb
    simp only [L, mem_filter] at ha hb
    have := h1 b hb.1
    have := hN' a ha.1
    omega
  have hAU : ∀ a ∈ U, ∀ b ∈ U, a ≤ b + DU := by
    intro a ha b hb
    simp only [U, mem_filter] at ha hb
    have := hN' a ha.1
    have := hN' b hb.1
    omega
  have bL := lindstrom_real L hL DL hAL m hm0
  have bU := lindstrom_real U hU DU hAU m hm0
  -- the analytic finish
  have hratio : Real.sqrt (((m : ℝ) + 1) / m) ≤ 1 + 1 / (2 * t) := by
    refine (sqrt_ratio_le hmpos).trans ?_
    have : 1 / (2 * (m : ℝ)) ≤ 1 / (2 * t) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have hsplitL : Real.sqrt (((m : ℝ) + 1) / m * DL)
      = Real.sqrt (((m : ℝ) + 1) / m) * Real.sqrt DL := Real.sqrt_mul (by positivity) _
  have hsplitU : Real.sqrt (((m : ℝ) + 1) / m * DU)
      = Real.sqrt (((m : ℝ) + 1) / m) * Real.sqrt DU := Real.sqrt_mul (by positivity) _
  have hDD : Real.sqrt (DL : ℝ) + Real.sqrt (DU : ℝ) ≤ Real.sqrt 2 * t ^ 2 := by
    have := sqrt_add_sqrt_le (Nat.cast_nonneg DL) (Nat.cast_nonneg DU)
    have e : ((DL : ℝ) + DU) = N := by exact_mod_cast hDsum
    rw [e, Real.sqrt_mul (by norm_num), hsqrtN] at this
    exact this
  have hρ0 : 0 ≤ Real.sqrt (((m : ℝ) + 1) / m) := Real.sqrt_nonneg _
  have hDL0 : 0 ≤ Real.sqrt (DL : ℝ) := Real.sqrt_nonneg _
  have hDU0 : 0 ≤ Real.sqrt (DU : ℝ) := Real.sqrt_nonneg _
  have hcardR : (#A : ℝ) = #L + #U := by exact_mod_cast hcard.symm
  -- |A| ≤ (m + 1) + ρ (√DL + √DU) ≤ (t + 2) + (1 + 1/(2t)) √2 t²
  have step1 : (#A : ℝ) ≤ ((m : ℝ) + 1) + Real.sqrt (((m : ℝ) + 1) / m) *
      (Real.sqrt DL + Real.sqrt DU) := by
    have bL' : (#L : ℝ) ≤ ((m : ℝ) + 1) / 2 + Real.sqrt (((m : ℝ) + 1) / m) * Real.sqrt DL := by
      rw [← hsplitL]; exact bL
    have bU' : (#U : ℝ) ≤ ((m : ℝ) + 1) / 2 + Real.sqrt (((m : ℝ) + 1) / m) * Real.sqrt DU := by
      rw [← hsplitU]; exact bU
    rw [hcardR]; linarith
  have step2 : Real.sqrt (((m : ℝ) + 1) / m) * (Real.sqrt DL + Real.sqrt DU)
      ≤ (1 + 1 / (2 * t)) * (Real.sqrt 2 * t ^ 2) := by
    apply mul_le_mul hratio hDD (by positivity) (by positivity)
  have step3 : (1 + 1 / (2 * t)) * (Real.sqrt 2 * t ^ 2) = Real.sqrt 2 * t ^ 2 + Real.sqrt 2 * t / 2 := by
    field_simp
  -- final comparison: √2 t/2 + t + 2 ≤ ε √2 t²
  have hfinal : Real.sqrt 2 * t / 2 + (t + 2) ≤ ε * Real.sqrt 2 * t ^ 2 := by
    have h4 : 4 * t ≤ ε * Real.sqrt 2 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hT4 ht0
      have hTt := mul_le_mul_of_nonneg_left htT (by positivity : 0 ≤ ε * Real.sqrt 2)
      nlinarith
    nlinarith
  rw [hsqrtN]
  calc (#A : ℝ) ≤ ((m : ℝ) + 1) + Real.sqrt (((m : ℝ) + 1) / m) *
      (Real.sqrt DL + Real.sqrt DU) := step1
    _ ≤ (t + 2) + (Real.sqrt 2 * t ^ 2 + Real.sqrt 2 * t / 2) := by
      rw [← step3]; linarith
    _ ≤ (1 + ε) * Real.sqrt 2 * t ^ 2 := by nlinarith

end Erdos864Sqrt2Proof
