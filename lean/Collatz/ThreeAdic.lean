import Mathlib

/-!
# The 3-adic condition: theorem C4 per prefix

Section 2.4 of `research_notes.md`. Fix every odd step of a word except the last. The last one sits
at a position `e + 2t` (positions of the right parity step by 2), and the word is real iff
`3^k ∣ T - 2^(e + 2t)`, where `T = 2^(m+2) - (terms of the earlier odd steps)`. Since `3 ∣ T - 2^e`
holds automatically (A4), and `4` has order `3^(k-1)` modulo `3^k`:

* `three_pow_dvd_four_pow_sub_one`: `3^k ∣ 4^t - 1 ↔ 3^(k-1) ∣ t` (lifting the exponent:
  `v_3(4^t - 1) = 1 + v_3(t)`).
* `exists_unique_four_pow`: in every window of `3^(k-1)` consecutive exponents, `4^t` meets each class
  `≡ 1 (mod 3)` modulo `3^k` exactly once.
* `C4_window`: so exactly one allowed last position in every `3^(k-1)` consecutive ones works.
* `C4_count`: among `A` consecutive allowed positions, the number that work is `⌊A / 3^(k-1)⌋` or
  one more.
* `A4_target`: the hypothesis `3 ∣ T - 2^e` of the above holds for every prefix (theorem A4).

Summed over prefixes this gives `|N(k, m) - W(k, m) / 3^(k-1)| < C(m-2, k-1)` (the summation itself
is not formalized here).
-/

namespace Collatz

/-- **Lifting the exponent** for `4 = 1 + 3`: `3^k ∣ 4^t - 1 ↔ 3^(k-1) ∣ t` for `k ≥ 1`. -/
theorem three_pow_dvd_four_pow_sub_one {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (3 : ℤ) ^ k ∣ 4 ^ t - 1 ↔ 3 ^ (k - 1) ∣ t := by
  have hLTE := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide) (x := 4) (y := 1)
    (by norm_num) (by norm_num) t
  have h33 : emultiplicity ((3 : ℕ) : ℤ) (4 - 1) = ((1 : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_coe]
    norm_num
  rw [one_pow, h33] at hLTE
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, pow_dvd_iff_le_emultiplicity, hLTE,
    pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity 3 t = E
  induction E using ENat.recTopCoe with
  | top => simp
  | coe v =>
    norm_cast
    omega

/-- Within a window shorter than `3^(k-1)`, the powers `4^t` are distinct modulo `3^k`. -/
theorem four_pow_inj {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h21 : t₂ < t₁ + 3 ^ (k - 1))
    (h : (3 : ℤ) ^ k ∣ 4 ^ t₂ - 4 ^ t₁) : t₁ = t₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  have hfac : (4 : ℤ) ^ (t₁ + d) - 4 ^ t₁ = 4 ^ t₁ * (4 ^ d - 1) := by ring
  rw [hfac] at h
  have hcop : IsCoprime ((3 : ℤ) ^ k) (4 ^ t₁) := by
    apply IsCoprime.pow
    exact ⟨-1, 1, by norm_num⟩
  have hd : (3 : ℤ) ^ k ∣ 4 ^ d - 1 := hcop.dvd_of_dvd_mul_left h
  rw [three_pow_dvd_four_pow_sub_one hk] at hd
  have : d = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem four_pow_emod_three (t : ℕ) : (4 : ℤ) ^ t % 3 = 1 := by
  have h := sub_dvd_pow_sub_pow (4 : ℤ) 1 t
  rw [one_pow] at h
  norm_num at h
  omega

/-- **Exactly one per window.** For `k ≥ 1` and `U ≡ 1 (mod 3)`, every window of `3^(k-1)`
consecutive exponents contains exactly one `t` with `4^t ≡ U (mod 3^k)`. -/
theorem exists_unique_four_pow {k : ℕ} (hk : 1 ≤ k) (U : ℤ) (hU : (3 : ℤ) ∣ U - 1) (s : ℕ) :
    ∃! t, s ≤ t ∧ t < s + 3 ^ (k - 1) ∧ (3 : ℤ) ^ k ∣ U - 4 ^ t := by
  set P := 3 ^ (k - 1) with hP
  have h3k : (3 : ℤ) ^ k = 3 * (P : ℤ) := by
    rw [hP]
    push_cast
    rw [← pow_succ']
    congr 1
    omega
  have hPpos : (0 : ℤ) < P := by positivity
  -- the classes = 1 (mod 3) in [0, 3^k)
  let R : Finset ℤ := (Finset.range P).image (fun j : ℕ => 3 * (j : ℤ) + 1)
  have hR : R.card = P := by
    rw [Finset.card_image_of_injective _ (by intro a b h; simp only at h; exact_mod_cast (by omega : (a : ℤ) = b))]
    simp
  have hmem : ∀ r : ℤ, 0 ≤ r → r < 3 ^ k → r % 3 = 1 → r ∈ R := by
    intro r h0 h1 h2
    rw [h3k] at h1
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ r / 3)
    simp only [R, Finset.mem_image, Finset.mem_range]
    refine ⟨j, ?_, by omega⟩
    have : (j : ℤ) < P := by omega
    exact_mod_cast this
  have h3kpos : (0 : ℤ) < 3 ^ k := by positivity
  -- 4^t mod 3^k, for t in the window, lands in R and is injective
  let f : ∀ t ∈ Finset.Ico s (s + P), ℤ := fun t _ => (4 : ℤ) ^ t % 3 ^ k
  have hf : ∀ t ht, f t ht ∈ R := by
    intro t _
    apply hmem
    · exact Int.emod_nonneg _ h3kpos.ne'
    · exact Int.emod_lt_of_pos _ h3kpos
    · rw [Int.emod_emod_of_dvd _ (dvd_pow_self 3 (by omega)), four_pow_emod_three]
  have hinj : ∀ t₁ t₂ ht₁ ht₂, f t₁ ht₁ = f t₂ ht₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    simp only [Finset.mem_Ico] at ht₁ ht₂
    have hdvd : (3 : ℤ) ^ k ∣ 4 ^ t₂ - 4 ^ t₁ := Int.ModEq.dvd heq
    rcases le_total t₁ t₂ with h | h
    · exact four_pow_inj hk h (by omega) hdvd
    · exact (four_pow_inj hk h (by omega) (by rw [← neg_sub]; exact hdvd.neg_right)).symm
  have hcard : R.card ≤ (Finset.Ico s (s + P)).card := by simp [hR]
  have hUmem : U % 3 ^ k ∈ R := by
    apply hmem
    · exact Int.emod_nonneg _ h3kpos.ne'
    · exact Int.emod_lt_of_pos _ h3kpos
    · rw [Int.emod_emod_of_dvd _ (dvd_pow_self 3 (by omega))]
      omega
  obtain ⟨t, ht, heq⟩ := Finset.surj_on_of_inj_on_of_card_le f hf hinj hcard _ hUmem
  simp only [Finset.mem_Ico] at ht
  have hgood : (3 : ℤ) ^ k ∣ U - 4 ^ t := Int.ModEq.dvd heq.symm
  refine ⟨t, ⟨ht.1, ht.2, hgood⟩, ?_⟩
  rintro t' ⟨h1, h2, h3⟩
  have hdvd : (3 : ℤ) ^ k ∣ 4 ^ t - 4 ^ t' := by
    have := dvd_sub h3 hgood
    rwa [show U - 4 ^ t' - (U - 4 ^ t) = 4 ^ t - 4 ^ t' by ring] at this
  rcases le_total t' t with h | h
  · exact four_pow_inj hk h (by omega) hdvd
  · exact (four_pow_inj hk h (by omega) (by rw [← neg_sub]; exact hdvd.neg_right)).symm

/-- **Theorem C4, per prefix.** If `3 ∣ T - 2^e`, then among any `3^(k-1)` consecutive positions
`e + 2t` exactly one satisfies `3^k ∣ T - 2^(e + 2t)`. -/
theorem C4_window {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (T : ℤ) (hT : (3 : ℤ) ∣ T - 2 ^ e) (s : ℕ) :
    ∃! t, s ≤ t ∧ t < s + 3 ^ (k - 1) ∧ (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t) := by
  obtain ⟨a, b, hab⟩ : IsCoprime ((2 : ℤ) ^ e) (3 ^ k) := by
    apply IsCoprime.pow
    exact ⟨-1, 1, by norm_num⟩
  have key : ∀ t : ℕ, (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t) ↔ (3 : ℤ) ^ k ∣ a * T - 4 ^ t := by
    intro t
    have h4 : (2 : ℤ) ^ (e + 2 * t) = 2 ^ e * 4 ^ t := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h4]
    constructor
    · intro h
      have : a * T - 4 ^ t = a * (T - 2 ^ e * 4 ^ t) - 3 ^ k * (b * 4 ^ t) := by
        linear_combination (4 : ℤ) ^ t * hab
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
    · intro h
      have : T - 2 ^ e * 4 ^ t = 2 ^ e * (a * T - 4 ^ t) + 3 ^ k * (b * T) := by
        linear_combination (-T) * hab
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  have hU : (3 : ℤ) ∣ a * T - 1 := by
    have h3 : (3 : ℤ) ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    have : a * T - 1 = a * (T - 2 ^ e) - b * 3 ^ k := by linear_combination hab
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hT _) (dvd_mul_of_dvd_right h3 _)
  obtain ⟨t, ⟨h1, h2, h3⟩, huniq⟩ := exists_unique_four_pow hk (a * T) hU s
  refine ⟨t, ⟨h1, h2, (key t).2 h3⟩, ?_⟩
  rintro t' ⟨a1, a2, a3⟩
  exact huniq t' ⟨a1, a2, (key t').1 a3⟩

/-- **Theorem C4, the count per prefix.** Among `A` consecutive allowed positions, the number that
satisfy the condition is `⌊A / 3^(k-1)⌋` or `⌊A / 3^(k-1)⌋ + 1`. -/
theorem C4_count {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (T : ℤ) (hT : (3 : ℤ) ∣ T - 2 ^ e) (A s : ℕ) :
    A / 3 ^ (k - 1) ≤
        ((Finset.Ico s (s + A)).filter (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t))).card ∧
      ((Finset.Ico s (s + A)).filter (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t))).card ≤
        A / 3 ^ (k - 1) + 1 := by
  set P := 3 ^ (k - 1) with hP
  have hPpos : 0 < P := by positivity
  induction A using Nat.strong_induction_on generalizing s with
  | _ A ih =>
  by_cases hA : A < P
  · rw [Nat.div_eq_of_lt hA]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [zero_add]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
    exact (C4_window hk e T hT s).unique ⟨hx.1.1, by omega, hx.2⟩ ⟨hy.1.1, by omega, hy.2⟩
  · rw [not_lt] at hA
    have hsplit : Finset.Ico s (s + A) =
        Finset.Ico s (s + P) ∪ Finset.Ico (s + P) (s + P + (A - P)) := by
      rw [show s + P + (A - P) = s + A by omega]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico s (s + P)) (Finset.Ico (s + P) (s + P + (A - P))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hone : ((Finset.Ico s (s + P)).filter
        (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t))).card = 1 := by
      obtain ⟨t, ht, huniq⟩ := C4_window hk e T hT s
      rw [Finset.card_eq_one]
      refine ⟨t, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact huniq x ⟨h1, h2, h3⟩
      · rintro rfl
        exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
    rw [hone]
    have hrest := ih (A - P) (by omega) (s + P)
    have hdiv : A / P = (A - P) / P + 1 := by
      conv_lhs => rw [show A = (A - P) + P by omega]
      exact Nat.add_div_right _ hPpos
    omega

/-- **A4 in the form `C4_window` needs.** If the earlier odd steps contribute `3 B` and the last
position `e` has the parity of `m`, then `3 ∣ (2^(m+2) - 3 B) - 2^e`. -/
theorem A4_target (m e : ℕ) (B : ℤ) (h : e % 2 = m % 2) : (3 : ℤ) ∣ (2 ^ (m + 2) - 3 * B) - 2 ^ e := by
  have h2 : ∀ a b : ℕ, a ≤ b → a % 2 = b % 2 → (3 : ℤ) ∣ 2 ^ b - 2 ^ a := by
    intro a b hab hp
    obtain ⟨j, rfl⟩ : ∃ j, b = a + 2 * j := ⟨(b - a) / 2, by omega⟩
    have : (2 : ℤ) ^ (a + 2 * j) - 2 ^ a = 2 ^ a * (4 ^ j - 1) := by
      rw [pow_add, pow_mul]
      ring
    rw [this]
    apply dvd_mul_of_dvd_right
    have := four_pow_emod_three j
    omega
  have hme : (3 : ℤ) ∣ 2 ^ (m + 2) - 2 ^ e := by
    rcases le_total e (m + 2) with hle | hle
    · exact h2 e (m + 2) hle (by omega)
    · have := h2 (m + 2) e hle (by omega)
      rw [← neg_sub]
      exact this.neg_right
  have : (2 ^ (m + 2) - 3 * B) - 2 ^ e = (2 ^ (m + 2) - 2 ^ e) - 3 * B := by ring
  rw [this]
  exact dvd_sub hme (dvd_mul_right _ _)

end Collatz
