import IGBlueprint.Lib.N30_1FinKoebeDefs

/-!
# Node 30.1, Koebe's circle domain theorem: the reflected copies of the domain

The copies `cp i w` of the domain `dom (K 0)` after `i` steps, labelled by words `w` (the first letter
is the outermost hole), for the words `Val i w` which are reached after `i` steps. They are injective,
holomorphic or antiholomorphic by the parity of the length, lie in the hole of the first letter, and
different words have disjoint copies. Reduced words with `|w| n ≤ i` are reached.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

/-- Reflection in the circle of centre `c` and radius `r`. -/
def rf (c : ℂ) (r : ℝ) (y : ℂ) : ℂ := c + r ^ 2 / starRingEnd ℂ (y - c)

theorem rf_injOn (c : ℂ) {r : ℝ} (hr : 0 < r) : InjOn (rf c r) (closedBall c r)ᶜ := by
  intro x _ y _ h
  have hr' : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hr.ne')
  have h2 : ((r : ℂ) ^ 2) * (starRingEnd ℂ (x - c))⁻¹ = (r : ℂ) ^ 2 * (starRingEnd ℂ (y - c))⁻¹ := by
    simpa [rf, div_eq_mul_inv] using h
  have h3 := inv_injective (mul_left_cancel₀ hr' h2)
  exact sub_left_injective ((starRingEnd ℂ).injective h3)

theorem rf_mem (c : ℂ) {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : y ∈ (closedBall c r)ᶜ) :
    rf c r y ∈ closedBall c r := by
  have hy' : r < ‖y - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
  rw [mem_closedBall, dist_eq_norm]
  have : rf c r y - c = r ^ 2 / starRingEnd ℂ (y - c) := by simp [rf]
  rw [this, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    RCLike.norm_conj, div_le_iff₀ (hr.trans hy')]
  nlinarith

/-- The `m`-fold complex conjugation. -/
def tw (m : ℕ) : ℂ → ℂ := (starRingEnd ℂ)^[m]

theorem tw_cases (m : ℕ) : (tw m = id ∧ tw (m + 1) = starRingEnd ℂ) ∨
    (tw m = starRingEnd ℂ ∧ tw (m + 1) = id) := by
  induction m with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨h2, ?_⟩
      rw [tw, Function.iterate_succ', ← tw, h2]
      funext z; simp
    · left
      refine ⟨h2, ?_⟩
      rw [tw, Function.iterate_succ', ← tw, h2]
      funext z; simp

theorem tw_succ (m : ℕ) (z : ℂ) : tw (m + 1) z = starRingEnd ℂ (tw m z) := by
  rw [tw, Function.iterate_succ_apply']; rfl

theorem tw_tw (m : ℕ) (z : ℂ) : tw m (tw m z) = z := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem tw_sub (m : ℕ) (z w : ℂ) : tw m (z - w) = tw m z - tw m w := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem norm_tw (m : ℕ) (z : ℂ) : ‖tw m z‖ = ‖z‖ := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem tw_inj (m : ℕ) : Function.Injective (tw m) :=
  Function.LeftInverse.injective (tw_tw m)

theorem continuous_tw (m : ℕ) : Continuous (tw m) := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact continuous_id
  · rw [h]; exact continuous_conj

/-- `tw m ∘ f ∘ tw m` is holomorphic where `f` is. -/
theorem tw_conj_diff (m : ℕ) {f : ℂ → ℂ} {y : ℂ} (hf : DifferentiableAt ℂ f y) :
    DifferentiableAt ℂ (tw m ∘ f ∘ tw m) (tw m y) := by
  rcases tw_cases m with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact hf
  · rw [h]; exact hf.conj_conj

/-- `tw (m+1) ∘ rf c r ∘ f ∘ tw m` is holomorphic where `f` is and `f ≠ c`. -/
theorem tw_rf_diff (m : ℕ) {f : ℂ → ℂ} {y c : ℂ} {r : ℝ} (hf : DifferentiableAt ℂ f y)
    (hc : f y ≠ c) : DifferentiableAt ℂ (tw (m + 1) ∘ rf c r ∘ f ∘ tw m) (tw m y) := by
  have h1 : DifferentiableAt ℂ (fun x => starRingEnd ℂ c + r ^ 2 / (f x - c)) y :=
    (differentiableAt_const _).add ((differentiableAt_const _).div (hf.sub_const c)
      (sub_ne_zero.2 hc))
  have h2 : (tw (m + 1) ∘ rf c r ∘ f ∘ tw m)
      = tw m ∘ (fun x => starRingEnd ℂ c + r ^ 2 / (f x - c)) ∘ tw m := by
    funext x
    simp only [Function.comp_apply, rf]
    rcases tw_cases m with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  rw [h2]
  exact tw_conj_diff m h1

variable {n : ℕ} [NeZero n]

/-- The words which are reached after `i` steps. -/
inductive Val : ℕ → List (Fin n) → Prop
  | nil (i : ℕ) : Val i []
  | new (i : ℕ) (w : List (Fin n)) : Val i w → w.head? ≠ some (sg n i) → Val (i + 1) (sg n i :: w)
  | old (i : ℕ) (k : Fin n) (w : List (Fin n)) : Val i (k :: w) → k ≠ sg n i → Val (i + 1) (k :: w)

/-- The copy of the domain with label `w` after `i` steps. -/
def cp (c : ℕ → ℂ) (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : ℕ → List (Fin n) → ℂ → ℂ
  | 0, _ => id
  | i + 1, [] => h i ∘ cp c r h i []
  | i + 1, k :: w => if k = sg n i then rf (c i) (r i) ∘ h i ∘ cp c r h i w
      else h i ∘ cp c r h i (k :: w)

section
variable {c : ℕ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}

theorem cp_nil (i : ℕ) : cp (n := n) c r h i [] = it h i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cp, ih]; rfl

theorem cp_new (i : ℕ) (w : List (Fin n)) :
    cp c r h (i + 1) (sg n i :: w) = rf (c i) (r i) ∘ h i ∘ cp c r h i w := by
  simp [cp]

theorem cp_old (i : ℕ) {k : Fin n} (w : List (Fin n)) (hk : k ≠ sg n i) :
    cp c r h (i + 1) (k :: w) = h i ∘ cp c r h i (k :: w) := by
  simp [cp, hk]

/-- Where the copy with label `w` lies. -/
def tgt (L : Fin n → Set ℂ) : List (Fin n) → Set ℂ
  | [] => dom L
  | k :: _ => L k

omit [NeZero n] in
theorem tgt_off {L : Fin n → Set ℂ} (hd : ∀ i j, i ≠ j → Disjoint (L i) (L j)) {w : List (Fin n)}
    {k : Fin n} (hk : w.head? ≠ some k) : tgt L w ⊆ (L k)ᶜ := by
  cases w with
  | nil => exact compl_subset_compl.2 (subset_iUnion L k)
  | cons l w =>
    have : l ≠ k := by simpa using hk
    exact (hd l k this).subset_compl_right

omit [NeZero n] in
theorem dom_isOpen {L : Fin n → Set ℂ} (hL : Config L) : IsOpen (dom L) :=
  (isClosed_iUnion_of_finite fun j => (hL.comp j).isClosed).isOpen_compl

variable {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ}

theorem cp_maps (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) :
    MapsTo (cp c r h i w) (dom (K 0)) (tgt (K i) w) := by
  induction hw with
  | nil i => rw [cp_nil]; exact (hs.onto i).mapsTo
  | new i w _ hk ih =>
    intro x hx
    rw [cp_new]
    have h1 : cp c r h i w x ∈ (K i (sg n i))ᶜ := tgt_off (hs.cfg i).disj hk (ih hx)
    change _ ∈ K (i + 1) (sg n i)
    rw [hs.hole i]
    exact rf_mem _ (hs.pos i) ((hs.img i).mapsTo h1)
  | old i k w _ hk ih =>
    intro x hx
    rw [cp_old i w hk]
    change _ ∈ K (i + 1) k
    rw [hs.next i k hk]
    exact mem_image_of_mem _ (ih hx)

/-- A copy lies outside every hole which is not its first letter. -/
theorem cp_off (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) {k : Fin n}
    (hk : w.head? ≠ some k) {x : ℂ} (hx : x ∈ dom (K 0)) : cp c r h i w x ∈ (K i k)ᶜ :=
  tgt_off (hs.cfg i).disj hk (cp_maps hs hw hx)

theorem cp_inj (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) :
    InjOn (cp c r h i w) (dom (K 0)) := by
  induction hw with
  | nil i => rw [cp_nil]; exact (hs.onto i).injOn
  | new i w hw hk ih =>
    intro x hx y hy hxy
    rw [cp_new] at hxy
    have hx1 := cp_off hs hw hk hx
    have hy1 := cp_off hs hw hk hy
    exact ih hx hy ((hs.img i).injOn hx1 hy1
      (rf_injOn _ (hs.pos i) ((hs.img i).mapsTo hx1) ((hs.img i).mapsTo hy1) hxy))
  | old i k w hw hk ih =>
    intro x hx y hy hxy
    rw [cp_old i w hk] at hxy
    have hk' : (k :: w).head? ≠ some (sg n i) := by simpa using hk
    exact ih hx hy ((hs.img i).injOn (cp_off hs hw hk' hx) (cp_off hs hw hk' hy) hxy)

theorem cp_diff (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} (hw : Val i w) :
    DifferentiableOn ℂ (tw w.length ∘ cp c r h i w) (dom (K 0)) := by
  have hΩ : IsOpen (dom (K 0)) := dom_isOpen (hs.cfg 0)
  have hd : ∀ i, ∀ y ∈ (K i (sg n i))ᶜ, DifferentiableAt ℂ (h i) y := fun i y hy =>
    (hs.uni i).diff.differentiableAt (((hs.cfg i).comp _).isClosed.isOpen_compl.mem_nhds hy)
  induction hw with
  | nil i =>
    rw [cp_nil]
    have h1 := (hs.tot i).diff
    exact h1
  | new i w hw hk ih =>
    intro x hx
    have hx1 := cp_off hs hw hk hx
    have h1 := (ih x hx).differentiableAt (hΩ.mem_nhds hx)
    have hne : h i (cp c r h i w x) ≠ c i := by
      intro he
      have := (hs.img i).mapsTo hx1
      rw [he] at this
      exact this (mem_closedBall_self (hs.pos i).le)
    have h2 := tw_rf_diff w.length (r := r i) (hd i _ hx1) hne
    refine DifferentiableAt.differentiableWithinAt ?_
    have h3 : tw (sg n i :: w).length ∘ cp c r h (i + 1) (sg n i :: w)
        = (tw (w.length + 1) ∘ rf (c i) (r i) ∘ h i ∘ tw w.length) ∘ (tw w.length ∘ cp c r h i w) := by
      rw [cp_new]; funext y; simp [tw_tw]
    rw [h3]
    exact DifferentiableAt.comp x h2 h1
  | old i k w hw hk ih =>
    intro x hx
    have hk' : (k :: w).head? ≠ some (sg n i) := by simpa using hk
    have hx1 := cp_off hs hw hk' hx
    have h1 := (ih x hx).differentiableAt (hΩ.mem_nhds hx)
    have h2 := tw_conj_diff (k :: w).length (hd i _ hx1)
    refine DifferentiableAt.differentiableWithinAt ?_
    have h3 : tw (k :: w).length ∘ cp c r h (i + 1) (k :: w)
        = (tw (k :: w).length ∘ h i ∘ tw (k :: w).length) ∘
          (tw (k :: w).length ∘ cp c r h i (k :: w)) := by
      rw [cp_old i w hk]; funext y; simp only [Function.comp_apply, tw_tw]
    rw [h3]
    exact DifferentiableAt.comp x h2 h1

/-- The copies of different words are disjoint. -/
theorem cp_disj (hs : Setup K q R ψ c r h) (i : ℕ) : ∀ w w' : List (Fin n), Val i w → Val i w' →
    w ≠ w' → ∀ x ∈ dom (K 0), ∀ y ∈ dom (K 0), cp c r h i w x ≠ cp c r h i w' y := by
  induction i with
  | zero =>
    intro w w' hw hw' hne
    cases hw; cases hw'; exact absurd rfl hne
  | succ i ih =>
    intro w w' hw hw' hne x hx y hy he
    have h1 := cp_maps hs hw hx
    have h2 := cp_maps hs hw' hy
    by_cases hh : w.head? = w'.head?
    · cases hw with
      | nil => cases w' with
        | nil => exact hne rfl
        | cons k w' => simp at hh
      | new _ v hv hk =>
        cases w' with
        | nil => simp at hh
        | cons k v' =>
          have hkk : k = sg n i := by simpa using hh.symm
          subst hkk
          cases hw' with
          | new _ _ hv' hk' =>
            rw [cp_new, cp_new] at he
            have hx1 := cp_off hs hv hk hx
            have hy1 := cp_off hs hv' hk' hy
            refine ih v v' hv hv' (fun e => hne (by rw [e])) x hx y hy ((hs.img i).injOn hx1 hy1
              (rf_injOn _ (hs.pos i) ((hs.img i).mapsTo hx1) ((hs.img i).mapsTo hy1) he))
          | old _ _ _ _ h0 => exact h0 rfl
      | old _ k v hv hk =>
        cases w' with
        | nil => simp at hh
        | cons l v' =>
          have hkk : l = k := by simpa using hh.symm
          subst hkk
          cases hw' with
          | new _ _ _ _ => exact hk rfl
          | old _ _ _ hv' _ =>
            rw [cp_old i _ hk, cp_old i _ hk] at he
            have h0 : ∀ u : List (Fin n), (l :: u).head? ≠ some (sg n i) := by simpa using hk
            exact ih _ _ hv hv' hne x hx y hy ((hs.img i).injOn (cp_off hs hv (h0 _) hx)
              (cp_off hs hv' (h0 _) hy) he)
    · cases w with
      | nil => cases w' with
        | nil => exact hh rfl
        | cons k v =>
          rw [he] at h1
          exact h1 (mem_iUnion.2 ⟨k, h2⟩)
      | cons k v =>
        have h3 := cp_off hs hw' (k := k) (fun e => hh (by rw [e]; rfl)) hy
        rw [← he] at h3
        exact h3 h1

/-- Reduced words of length at most `i / n` are reached after `i` steps. -/
theorem val_of_reduced (w : List (Fin n)) : w.IsChain (· ≠ ·) → ∀ i, w.length * n ≤ i → Val i w := by
  induction w with
  | nil => intro _ i _; exact Val.nil i
  | cons k w ih =>
    intro hc i hi
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hi' : w.length * n + n ≤ i := by simpa [Nat.succ_mul] using hi
    have hex : ∃ t, t < i ∧ i - n ≤ t ∧ sg n t = k := by
      refine ⟨i - n + ((k : ℕ) + (n - (i - n) % n)) % n, ?_, Nat.le_add_right _ _, ?_⟩
      · have := Nat.mod_lt ((k : ℕ) + (n - (i - n) % n)) hn
        omega
      · apply Fin.ext
        simp only [sg, Fin.ofNat]
        have h1 := Nat.mod_lt (i - n) hn
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : i - n + ((k : ℕ) + (n - (i - n) % n)) = (k : ℕ) + n * ((i - n) / n + 1) := by
          have := Nat.div_add_mod (i - n) n
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    obtain ⟨t, ht1, ht2, ht3, hmax⟩ : ∃ t, t < i ∧ i - n ≤ t ∧ sg n t = k ∧
        ∀ t', t < t' → t' < i → sg n t' ≠ k := by
      classical
      let P : ℕ → Prop := fun t => t < i ∧ i - n ≤ t ∧ sg n t = k
      obtain ⟨t₀, h0⟩ := hex
      have hP : P (Nat.findGreatest P i) := Nat.findGreatest_spec (P := P) h0.1.le h0
      refine ⟨Nat.findGreatest P i, hP.1, hP.2.1, hP.2.2, fun t' h1 h2 h3 => ?_⟩
      exact Nat.findGreatest_is_greatest h1 h2.le ⟨h2, hP.2.1.trans h1.le, h3⟩
    have hcw : w.IsChain (· ≠ ·) := hc.tail
    have hhd : w.head? ≠ some (sg n t) := by
      rw [ht3]
      cases w with
      | nil => simp
      | cons l w =>
        have := (List.isChain_cons_cons.1 hc).1
        simpa using this.symm
    have h1 : Val (t + 1) (k :: w) := by
      rw [← ht3]
      exact Val.new t w (ih hcw t (by omega)) hhd
    refine Nat.le_induction (P := fun s _ => s ≤ i → Val s (k :: w)) (fun _ => h1) ?_ i ht1 le_rfl
    intro s hs hv hsi
    exact Val.old s k w (hv (by omega)) (hmax s hs (by omega)).symm

end

end IGBlueprint.Lib.N30_1FinKoebe
