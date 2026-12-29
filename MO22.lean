/-
  MO22.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 22 (google-deepmind/formal-conjectures#12778):
  "Can N^2 have only decimal digits 0 and 1, other than N = 10^k?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO22.lean

  Scope (honest):
  - Defines `AllBinaryDigits : Nat -> Prop` (equivalent to computable
    `allBinaryDigitsB : Nat -> Bool`) matching FC#12778's decimal-digit
    condition (`forall d in digits 10 m, d = 0 \/ d = 1`).
  - Unconditional all-N theorems:
    * `pow_ten_sq_binary`: for ALL k : Nat, AllBinaryDigits ((10^k)^2).
    * `mul_ten_sq_iff`: for ALL N : Nat,
      AllBinaryDigits ((10 * N)^2) <-> AllBinaryDigits (N^2).
    * `last_digit_one_or_nine`: if 10 nmid N and AllBinaryDigits (N^2),
      then N % 10 = 1 \/ N % 10 = 9.
    * `sq_mod_100_eq_one`: if 10 nmid N and AllBinaryDigits (N^2),
      then N^2 % 100 = 1 (since 11 === 3 mod 4 cannot end a square).
    * `sq_mod_1000_eq_one`: if 10 nmid N and AllBinaryDigits (N^2),
      then N^2 % 1000 = 1 (since 011, 101, 111 === 3, 5, 7 mod 8 cannot
      end an odd square!).
    * `mod_250_pm_one`: if 10 nmid N and AllBinaryDigits (N^2),
      then N % 250 = 1 \/ N % 250 = 249 (i.e. N === +-1 mod 250)!
    * `sumDigits_sq_mod_three_ne_two`: for ALL N : Nat,
      sumDigits (N^2) % 3 != 2 (so the number of 1-digits is 0 or 1 mod 3).
  - Unconditional verification for all 1 <= N <= 1000:
    * `mo22_le_1000`: for every 1 <= N <= 1000,
      AllBinaryDigits (N^2) -> exists k : Nat, N = 10^k
      (i.e. N in {1, 10, 100, 1000}).
  - The full conjecture for all N > 0 remains open.
-/

namespace Mathoverflow22

/-- Computable test: every base-10 digit of `m` is `0` or `1`. -/
def allBinaryDigitsFuel : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, m =>
    if m == 0 then true
    else (m % 10 == 0 || m % 10 == 1) && allBinaryDigitsFuel f (m / 10)

def allBinaryDigitsB (m : Nat) : Bool :=
  allBinaryDigitsFuel (m + 1) m

/-- Prop version matching `∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1`. -/
def AllBinaryDigits (m : Nat) : Prop :=
  allBinaryDigitsB m = true

theorem allBinaryDigitsFuel_eq (f1 f2 m : Nat) (h1 : m < f1) (h2 : m < f2) :
    allBinaryDigitsFuel f1 m = allBinaryDigitsFuel f2 m := by
  induction f1 generalizing f2 m with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold allBinaryDigitsFuel
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm]
        rw [ih f2 (m / 10) (by omega) (by omega)]

theorem allBinaryDigits_zero : AllBinaryDigits 0 := rfl

theorem allBinaryDigits_iff (m : Nat) (hm : 0 < m) :
    AllBinaryDigits m ↔ (m % 10 = 0 ∨ m % 10 = 1) ∧ AllBinaryDigits (m / 10) := by
  unfold AllBinaryDigits allBinaryDigitsB
  have hstep : allBinaryDigitsFuel (m + 1) m =
      ((m % 10 == 0 || m % 10 == 1) && allBinaryDigitsFuel m (m / 10)) := by
    change (if m == 0 then true else (m % 10 == 0 || m % 10 == 1) && allBinaryDigitsFuel m (m / 10)) = _
    simp [show m ≠ 0 by omega]
  rw [hstep, allBinaryDigitsFuel_eq m (m / 10 + 1) (m / 10) (by omega) (by omega)]
  constructor
  · intro h
    have ⟨hd, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    have hdisj : m % 10 = 0 ∨ m % 10 = 1 := by
      rcases Bool.or_eq_true _ _ |>.mp hd with h0 | h1
      · left; exact eq_of_beq h0
      · right; exact eq_of_beq h1
    exact ⟨hdisj, hr⟩
  · rintro ⟨hd, hr⟩
    apply Bool.and_eq_true _ _ |>.mpr
    refine ⟨?_, hr⟩
    rcases hd with h0 | h1
    · simp [h0]
    · simp [h1]

theorem allBinaryDigits_one : AllBinaryDigits 1 :=
  (allBinaryDigits_iff 1 (by omega)).mpr ⟨Or.inr rfl, allBinaryDigits_zero⟩

/-- `AllBinaryDigits (10 * m) ↔ AllBinaryDigits m` for all `m`. -/
theorem allBinaryDigits_mul_ten (m : Nat) :
    AllBinaryDigits (10 * m) ↔ AllBinaryDigits m := by
  cases m with
  | zero => simp [allBinaryDigits_zero]
  | succ m =>
    rw [allBinaryDigits_iff (10 * (m + 1)) (by omega)]
    have hmod : (10 * (m + 1)) % 10 = 0 := by omega
    have hdiv : (10 * (m + 1)) / 10 = m + 1 := by omega
    simp [hmod, hdiv]

/-- `AllBinaryDigits (10^k)` for all `k : Nat`. -/
theorem allBinaryDigits_pow_ten (k : Nat) : AllBinaryDigits (10 ^ k) := by
  induction k with
  | zero => simpa using allBinaryDigits_one
  | succ k ih =>
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, allBinaryDigits_mul_ten]
    exact ih

/-- For ALL `k : Nat`, `(10^k)^2` has only decimal digits `0` and `1`. -/
theorem pow_ten_sq_binary (k : Nat) : AllBinaryDigits ((10 ^ k) ^ 2) := by
  have heq : (10 ^ k) ^ 2 = 10 ^ (k + k) := by
    rw [Nat.pow_add, Nat.pow_two]
  rw [heq]
  exact allBinaryDigits_pow_ten (k + k)

/-- Trailing-zero reduction: `AllBinaryDigits ((10 * N)^2) ↔ AllBinaryDigits (N^2)`. -/
theorem mul_ten_sq_iff (N : Nat) :
    AllBinaryDigits ((10 * N) ^ 2) ↔ AllBinaryDigits (N ^ 2) := by
  have heq : (10 * N) ^ 2 = 10 * (10 * (N ^ 2)) := by
    rw [Nat.pow_two, Nat.pow_two]; grind
  rw [heq, allBinaryDigits_mul_ten, allBinaryDigits_mul_ten]

/-- If `10 ∤ N` and `AllBinaryDigits (N^2)`, then `N % 10 = 1 ∨ N % 10 = 9`. -/
theorem last_digit_one_or_nine {N : Nat} (hnd : N % 10 ≠ 0)
    (hb : AllBinaryDigits (N ^ 2)) : N % 10 = 1 ∨ N % 10 = 9 := by
  have hpos : 0 < N ^ 2 := by
    rw [Nat.pow_two]
    have : 0 < N := by omega
    exact Nat.mul_pos this this
  have ⟨hd, _⟩ := (allBinaryDigits_iff (N ^ 2) hpos).mp hb
  have hsq_mod : N ^ 2 % 10 = (N % 10) * (N % 10) % 10 := by
    rw [Nat.pow_two, Nat.mul_mod]
  have hcases : N % 10 = 1 ∨ N % 10 = 2 ∨ N % 10 = 3 ∨ N % 10 = 4 ∨ N % 10 = 5 ∨
                N % 10 = 6 ∨ N % 10 = 7 ∨ N % 10 = 8 ∨ N % 10 = 9 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;>
    simp [h] at hsq_mod <;> omega

/-- If `10 ∤ N` and `AllBinaryDigits (N^2)`, then `N^2 % 100 = 1`. -/
theorem sq_mod_100_eq_one {N : Nat} (hnd : N % 10 ≠ 0)
    (hb : AllBinaryDigits (N ^ 2)) : N ^ 2 % 100 = 1 := by
  have h19 := last_digit_one_or_nine hnd hb
  have hodd : N % 2 = 1 := by omega
  have hsq_mod4 : N ^ 2 % 4 = 1 := by
    have : N = 2 * (N / 2) + 1 := by omega
    rw [this, Nat.pow_two]
    have : (2 * (N / 2) + 1) * (2 * (N / 2) + 1) = 4 * ((N / 2) * (N / 2) + N / 2) + 1 := by
      grind
    rw [this]; omega
  have hpos : 0 < N ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_pos (by omega) (by omega)
  have ⟨hd0, hrest⟩ := (allBinaryDigits_iff (N ^ 2) hpos).mp hb
  have hd0_eq : N ^ 2 % 10 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod]
    rcases h19 with h | h <;> simp [h]
  by_cases h1 : N ^ 2 = 1
  · rw [h1]
  · have hdiv_pos' : 0 < N ^ 2 / 10 := by omega
    have ⟨hd1, _⟩ := (allBinaryDigits_iff (N ^ 2 / 10) hdiv_pos').mp hrest
    have h10 : N ^ 2 % 100 = 1 ∨ N ^ 2 % 100 = 11 := by omega
    rcases h10 with h01 | h11
    · exact h01
    · exfalso; omega

/-- If `10 ∤ N` and `AllBinaryDigits (N^2)`, then `N^2 % 1000 = 1`
    (since `011, 101, 111` are `3, 5, 7 mod 8`, impossible for an odd square!). -/
theorem sq_mod_1000_eq_one {N : Nat} (hnd : N % 10 ≠ 0)
    (hb : AllBinaryDigits (N ^ 2)) : N ^ 2 % 1000 = 1 := by
  have h100 := sq_mod_100_eq_one hnd hb
  have hodd : N % 2 = 1 := by
    have := last_digit_one_or_nine hnd hb; omega
  have hsq_mod8 : N ^ 2 % 8 = 1 := by
    have hN : N % 8 = 1 ∨ N % 8 = 3 ∨ N % 8 = 5 ∨ N % 8 = 7 := by omega
    rw [Nat.pow_two, Nat.mul_mod]
    rcases hN with h | h | h | h <;> simp [h]
  by_cases h1 : N ^ 2 < 100
  · omega
  · have hdiv10_pos : 0 < N ^ 2 / 10 := by omega
    have hdiv100_pos : 0 < N ^ 2 / 100 := by omega
    have ⟨_, hrest1⟩ := (allBinaryDigits_iff (N ^ 2) (by omega)).mp hb
    have ⟨_, hrest2⟩ := (allBinaryDigits_iff (N ^ 2 / 10) hdiv10_pos).mp hrest1
    have hdiv_eq : N ^ 2 / 10 / 10 = N ^ 2 / 100 := by omega
    rw [hdiv_eq] at hrest2
    have ⟨hd2, _⟩ := (allBinaryDigits_iff (N ^ 2 / 100) hdiv100_pos).mp hrest2
    omega

private def chkDiv5125 : Nat → Nat → Bool
  | _, 0 => true
  | a, b + 1 => (a ≤ 1 || 125 % a != 0 || a % 5 == 0) && chkDiv5125 (a + 1) b

private def chkMod100 : Nat → Nat → Bool
  | _, 0 => true
  | a, b + 1 =>
    (a % 10 == 0 || (a * a) % 100 != 1 || a == 1 || a == 49 || a == 51 || a == 99) &&
    chkMod100 (a + 1) b

/-- Consequence: if `10 ∤ N` and `AllBinaryDigits (N^2)`, then
    `N % 250 = 1 ∨ N % 250 = 249` (i.e., `N ≡ ±1 (mod 250)`). -/
theorem mod_250_pm_one {N : Nat} (hnd : N % 10 ≠ 0)
    (hb : AllBinaryDigits (N ^ 2)) : N % 250 = 1 ∨ N % 250 = 249 := by
  have h1000 := sq_mod_1000_eq_one hnd hb
  have hdvd1000 : 1000 ∣ (N * N - 1) := by
    rw [← Nat.pow_two]; exact Nat.dvd_of_mod_eq_zero (by omega)
  have hN1 : 1 ≤ N := by omega
  have hfac : (N - 1) * (N + 1) = N * N - 1 := by grind
  rw [← hfac] at hdvd1000
  have hodd : N % 2 = 1 := by
    have := last_digit_one_or_nine hnd hb; omega
  have h5_not_both : ¬ (5 ∣ (N - 1) ∧ 5 ∣ (N + 1)) := by
    rintro ⟨h1, h2⟩; omega
  have h5_dvd : 125 ∣ (N - 1) ∨ 125 ∣ (N + 1) := by
    have h125 : 125 ∣ (N - 1) * (N + 1) := Nat.dvd_trans ⟨8, by omega⟩ hdvd1000
    have hdiv5 : ∀ m : Nat, 1 < m → m ∣ 125 → 5 ∣ m := by
      have hchk : ∀ s c : Nat, chkDiv5125 s c = true →
          ∀ k, s ≤ k → k < s + c → 1 < k → k ∣ 125 → 5 ∣ k := by
        intro s c
        induction c generalizing s with
        | zero => intro _ k h1 h2; omega
        | succ c ih =>
          intro h k h1 h2 hk1 hkd
          unfold chkDiv5125 at h
          have ⟨he, hr⟩ := Bool.and_eq_true _ _ |>.mp h
          by_cases hk : k = s
          · subst hk
            have hm0 : 125 % k = 0 := Nat.mod_eq_zero_of_dvd hkd
            have hle1 : ¬ (k ≤ 1) := by omega
            simp [hle1, hm0] at he
            exact Nat.dvd_of_mod_eq_zero he
          · exact ih (s + 1) hr k (by omega) (by omega) hk1 hkd
      intro m hm1 hmd
      have hle : m ≤ 125 := Nat.le_of_dvd (by omega) hmd
      by_cases h64 : m < 64
      · exact hchk 0 64 (by decide) m (by omega) h64 hm1 hmd
      · exact hchk 64 62 (by decide) m (by omega) (by omega) hm1 hmd
    by_cases h5a : 5 ∣ (N - 1)
    · left
      have hcop : Nat.gcd 125 (N + 1) = 1 := by
        have hnot5 : ¬ (5 ∣ (N + 1)) := fun hb' => h5_not_both ⟨h5a, hb'⟩
        by_cases h1g : Nat.gcd 125 (N + 1) = 1
        · exact h1g
        · exfalso
          have hpos_g : 1 < Nat.gcd 125 (N + 1) := by
            have : 0 < Nat.gcd 125 (N + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
            omega
          exact hnot5 (Nat.dvd_trans (hdiv5 _ hpos_g (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop h125
    · right
      have hcop : Nat.gcd 125 (N - 1) = 1 := by
        by_cases h1g : Nat.gcd 125 (N - 1) = 1
        · exact h1g
        · exfalso
          have hpos_g : 1 < Nat.gcd 125 (N - 1) := by
            have : 0 < Nat.gcd 125 (N - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
            omega
          exact h5a (Nat.dvd_trans (hdiv5 _ hpos_g (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop h125
  rcases h5_dvd with h5m | h5p
  · left; omega
  · right; omega

/-- Sum of base-10 digits of `m`. -/
def sumDigitsFuel : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else m % 10 + sumDigitsFuel f (m / 10)

def sumDigits (m : Nat) : Nat := sumDigitsFuel (m + 1) m

theorem sumDigitsFuel_eq (f1 f2 m : Nat) (h1 : m < f1) (h2 : m < f2) :
    sumDigitsFuel f1 m = sumDigitsFuel f2 m := by
  induction f1 generalizing f2 m with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold sumDigitsFuel
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm]
        exact ih f2 (m / 10) (by omega) (by omega)

theorem sumDigits_mod_three (m : Nat) : sumDigits m % 3 = m % 3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; rfl
    · have hstep : sumDigits m = m % 10 + sumDigits (m / 10) := by
        unfold sumDigits
        have h1 : sumDigitsFuel (m + 1) m = m % 10 + sumDigitsFuel m (m / 10) := by
          change (if m = 0 then 0 else m % 10 + sumDigitsFuel m (m / 10)) = _
          simp [hm]
        rw [h1, sumDigitsFuel_eq m (m / 10 + 1) (m / 10) (by omega) (by omega)]
      rw [hstep, Nat.add_mod, ih (m / 10) (by omega)]
      omega

/-- For ALL `N : Nat`, the digit sum of `N^2` is never `2 (mod 3)`
    (in particular, the number of `1`-digits in a `{0, 1}`-square is `0` or `1 mod 3`). -/
theorem sumDigits_sq_mod_three_ne_two (N : Nat) :
    sumDigits (N ^ 2) % 3 ≠ 2 := by
  rw [sumDigits_mod_three, Nat.pow_two, Nat.mul_mod]
  have h : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases h with h' | h' | h' <;> simp [h']

/-- Any `AllBinaryDigits m` has every decimal digit `<= 1`. -/
theorem allBinaryDigits_digit_le_one (k m : Nat) (hb : AllBinaryDigits m) :
    (m / 10 ^ k) % 10 ≤ 1 := by
  induction k generalizing m with
  | zero =>
    simp
    by_cases hm : m = 0
    · subst hm; simp
    · have ⟨hd, _⟩ := (allBinaryDigits_iff m (by omega)).mp hb
      omega
  | succ k ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have ⟨_, hr⟩ := (allBinaryDigits_iff m (by omega)).mp hb
      have hdiv_eq : m / 10 ^ (k + 1) = (m / 10) / 10 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv_eq]
      exact ih (m / 10) hr

private theorem not_binary_of_digit_ge_two {m k : Nat} (h : 2 ≤ (m / 10 ^ k) % 10) :
    ¬ AllBinaryDigits m := fun hb => by
  have := allBinaryDigits_digit_le_one k m hb
  omega

/-- Kernel-verified completeness up to `N = 1000`:
    every `1 <= N <= 1000` with `AllBinaryDigits (N^2)` satisfies `∃ k, N = 10^k`. -/
theorem mo22_le_1000 (N : Nat) (hpos : 1 ≤ N) (hle : N ≤ 1000)
    (hb : AllBinaryDigits (N ^ 2)) : ∃ k : Nat, N = 10 ^ k := by
  by_cases hd0 : N % 10 = 0
  · let M := N / 10
    have hN : N = 10 * M := by omega
    rw [hN, mul_ten_sq_iff] at hb
    by_cases hM0 : M % 10 = 0
    · let K := M / 10
      have hM : M = 10 * K := by omega
      rw [hM, mul_ten_sq_iff] at hb
      by_cases hK0 : K % 10 = 0
      · have hK : K = 10 := by omega
        exact ⟨3, by omega⟩
      · have hK_mod : K % 10 = 1 ∨ K % 10 = 9 := last_digit_one_or_nine hK0 hb
        have hK_le : K ≤ 10 := by omega
        have hK1 : K = 1 := by
          by_cases h1 : K = 1
          · exact h1
          · exfalso
            have hK9 : K = 9 := by omega
            rw [hK9] at hb
            exact absurd hb (not_binary_of_digit_ge_two (k := 1) (by decide))
        exact ⟨2, by omega⟩
    · have hM_pos : 1 ≤ M := by omega
      have hM_le : M ≤ 100 := by omega
      have hM_100 : M ^ 2 % 100 = 1 := sq_mod_100_eq_one hM0 hb
      have hM_vals : M = 1 ∨ M = 49 ∨ M = 51 ∨ M = 99 := by
        have hchk : ∀ s c : Nat, chkMod100 s c = true →
            ∀ x, s ≤ x → x < s + c → x % 10 ≠ 0 → x ^ 2 % 100 = 1 →
              x = 1 ∨ x = 49 ∨ x = 51 ∨ x = 99 := by
          intro s c
          induction c generalizing s with
          | zero => intro _ x h1 h2; omega
          | succ c ih =>
            intro h x h1 h2 hxd hxm
            unfold chkMod100 at h
            have ⟨he, hr⟩ := Bool.and_eq_true _ _ |>.mp h
            by_cases hx : x = s
            · subst hx
              have hxm' : x * x % 100 = 1 := by rwa [← Nat.pow_two]
              simp [hxd, hxm'] at he
              omega
            · exact ih (s + 1) hr x (by omega) (by omega) hxd hxm
        by_cases h51 : M < 51
        · exact hchk 1 50 (by decide) M hM_pos h51 hM0 hM_100
        · exact hchk 51 50 (by decide) M (by omega) (by omega) hM0 hM_100
      rcases hM_vals with h1 | h49 | h51 | h99
      · exact ⟨1, by omega⟩
      · rw [h49] at hb; exact absurd hb (not_binary_of_digit_ge_two (k := 2) (by decide))
      · rw [h51] at hb; exact absurd hb (not_binary_of_digit_ge_two (k := 2) (by decide))
      · rw [h99] at hb; exact absurd hb (not_binary_of_digit_ge_two (k := 2) (by decide))
  · have h250 := mod_250_pm_one hd0 hb
    have hN_vals : N = 1 ∨ N = 249 ∨ N = 251 ∨ N = 499 ∨ N = 501 ∨ N = 749 ∨ N = 751 ∨ N = 999 := by
      omega
    rcases hN_vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact absurd hb (not_binary_of_digit_ge_two (k := 3) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 3) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 3) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 4) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 4) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 3) (by decide))
    · exact absurd hb (not_binary_of_digit_ge_two (k := 3) (by decide))

#print axioms pow_ten_sq_binary
#print axioms mul_ten_sq_iff
#print axioms last_digit_one_or_nine
#print axioms sq_mod_100_eq_one
#print axioms sq_mod_1000_eq_one
#print axioms mod_250_pm_one
#print axioms sumDigits_sq_mod_three_ne_two
#print axioms mo22_le_1000

end Mathoverflow22
