import IGBlueprint.Lib.N29_4FinOpt
import IGBlueprint.Lib.N29_4FinDrive
import InteractingSLE.Spec.Zhan.AvoidMart

/-! # Node 29.4: exit times and fair expectations

`Pre` packages the good event, the continuous driver and measurability. `Core` adds that the
point values of the mean and of its products with the Green function have constant expectation at
stopping times before the exit time `Sg M`. Both forms of hypothesis on the field give `Core`. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (greenH)
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The first coefficient along the path. -/
def Al (X : Ω → HalfPath) (w : Word) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  Ap (X ω) w t (Wb ω t) (e ω)

def Zs (X : Ω → HalfPath) (w : Word) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then max ‖(X ω).η t‖ |Al X w Wb e ω t| else 0

/-- The exit time from level `M`, capped at `M`. -/
def Sg (X : Ω → HalfPath) (w : Word) (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (M : ℝ) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (Zs X w G Wb e) (Ici M) 0 M.toNNReal ω

def A0 (w : Word) : ℝ := |∑ i, rr w i * xx w i| / 2 + 1

theorem A0_ge (w : Word) : 1 ≤ A0 w := by unfold A0; linarith [abs_nonneg (∑ i, rr w i * xx w i)]

structure Pre (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (w : Word) (G : Set Ω)
    (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) : Prop where
  Gm : MeasurableSet G
  G0 : P Gᶜ = 0
  val : ∀ ω ∈ G, (X ω).valid
  ηm : ∀ t, Measurable[F t] fun ω => (X ω).η t
  Wc : ∀ ω ∈ G, Continuous (Wb ω)
  Wi : ∀ ω ∈ G, ∀ t, Wb ω t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t)
  Wa : ∀ t, Measurable[nullAugmented F P t] fun ω => if ω ∈ G then Wb ω t else 0
  Aa : ∀ t, Measurable[nullAugmented F P t] fun ω => if ω ∈ G then Al X w Wb e ω t else 0

variable {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {w : Word} {G : Set Ω}
  {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}

theorem Pre.Gt (h : Pre P F X w G Wb e) (t : ℝ≥0) : MeasurableSet[nullAugmented F P t] G := by
  have := (measurableSet_nullAugmented_of_null (𝓕 := F) h.Gm.compl h.G0 t).compl
  rwa [compl_compl] at this

theorem Pre.ae (h : Pre P F X w G Wb e) : ∀ᵐ ω ∂P, ω ∈ G := by
  rw [ae_iff]; exact h.G0

theorem Pre.Ac (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) : Continuous (Al X w Wb e ω) :=
  Ap_cont (h.val ω hω) hw (h.Wc ω hω) _

theorem Pre.Zc (h : Pre P F X w G Wb e) (hw : w.legal) (ω : Ω) : Continuous (Zs X w G Wb e · ω) := by
  unfold Zs
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]; exact ((h.val ω hω).1.norm).max (h.Ac hw hω).abs
  · simp only [hω, if_false]; exact continuous_const

theorem Pre.Zm (h : Pre P F X w G Wb e) (t : ℝ≥0) :
    Measurable[nullAugmented F P t] (Zs X w G Wb e t) := by
  have h1 : Measurable[nullAugmented F P t] fun ω => ‖(X ω).η t‖ :=
    continuous_norm.measurable.comp ((h.ηm t).mono (le_nullAugmented F P t) le_rfl)
  have h2 : Measurable[nullAugmented F P t] fun ω => |if ω ∈ G then Al X w Wb e ω t else 0| :=
    continuous_abs.measurable.comp (h.Aa t)
  have e1 : Zs X w G Wb e t = fun ω => if ω ∈ G then
      max ‖(X ω).η t‖ |if ω ∈ G then Al X w Wb e ω t else 0| else (0 : ℝ) := by
    funext ω
    unfold Zs
    by_cases hω : ω ∈ G <;> simp [hω]
  rw [e1]
  exact Measurable.ite (m := nullAugmented F P t) (h.Gt t) (h1.max h2) measurable_const

theorem Pre.Sst (h : Pre P F X w G Wb e) (hw : w.legal) (M : ℝ) :
    ST (nullAugmented F P) (Sg X w G Wb e M) :=
  QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := nullAugmented F P)
    (fun t => h.Zm t) (h.Zc hw) isClosed_Ici _

theorem Sg_le (hM : 0 ≤ M) : (Sg X w G Wb e M ω : ℝ) ≤ M := by
  have : Sg X w G Wb e M ω ≤ M.toNNReal := hittingBtwn_le ω
  calc _ ≤ (M.toNNReal : ℝ) := by exact_mod_cast this
    _ = M := Real.coe_toNNReal _ hM

theorem Pre.Z0 (h : Pre P F X w G Wb e) (hw : w.legal) (ω : Ω) (hM : A0 w ≤ M) :
    Zs X w G Wb e 0 ω < M := by
  have hA := A0_ge w
  unfold Zs
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    have ha := h.val ω hω
    have hE : ∀ s, (X ω).edge s 0 = 0 := fun s => edge_flat ha (cap_zero ha) s
    have hW : Wb ω 0 = 0 := by
      have := h.Wi ω hω 0
      rw [hE, hE] at this; exact le_antisymm this.2 this.1
    have hV : ∀ i, VV (X ω) w 0 i = xx w i := fun i =>
      (((n29_3 _ ha).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).1
    have hA0 : Al X w Wb e ω 0 = (∑ i, rr w i * xx w i) / 2 := by
      unfold Al Ap AA; rw [hW, hE, hE]; simp only [hV]; ring
    rw [ha.2.1, norm_zero, hA0, abs_div, abs_two]
    refine max_lt (by linarith) ?_
    unfold A0 at hM; linarith
  · simp only [hω, if_false]; linarith

theorem Pre.Sbd (h : Pre P F X w G Wb e) (hw : w.legal) (hM : A0 w ≤ M) {s : ℝ≥0}
    (hs : s ≤ Sg X w G Wb e M ω) : Zs X w G Wb e s ω ≤ M := by
  have h1 := Zhan.mem_closure_compl_of_le_hittingBtwn (h.Zc hw ω)
    (F := Ici M) (by rw [mem_Ici, not_le]; exact h.Z0 hw ω hM) hs
  rw [compl_Ici, closure_Iio] at h1
  exact h1

theorem Pre.bd (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) (hM : A0 w ≤ M) {s : ℝ≥0}
    (hs : s ≤ Sg X w G Wb e M ω) : ‖(X ω).η s‖ ≤ M ∧ |Al X w Wb e ω s| ≤ M := by
  have := h.Sbd hw hM hs
  unfold Zs at this
  rw [if_pos hω] at this
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

theorem le_Sg {T : ℝ≥0} (hT : (T : ℝ) ≤ M) (hZ : ∀ s < T, Zs X w G Wb e s ω < M) :
    T ≤ Sg X w G Wb e M ω := by
  unfold Sg
  by_contra hlt
  rw [not_le] at hlt
  have hT' : T ≤ M.toNNReal := by rw [← NNReal.coe_le_coe]; exact hT.trans (Real.le_coe_toNNReal _)
  obtain ⟨j, hj, hj2⟩ := (hittingBtwn_lt_iff T hT').1 hlt
  exact absurd (hZ j hj.2) (not_lt.2 hj2)

theorem Pre.lt_double (h : Pre P F X w G Wb e) (hw : w.legal) (hM : A0 w ≤ M) :
    Sg X w G Wb e M ω < Sg X w G Wb e (2 * M) ω := by
  have hM1 : 1 ≤ M := (A0_ge w).trans hM
  set S := Sg X w G Wb e M ω with hS
  have h1 : ∀ᶠ t in 𝓝 S, Zs X w G Wb e t ω < 2 * M := ((h.Zc hw ω).tendsto S).eventually_lt_const
    (by linarith [h.Sbd hw hM (le_refl S)])
  obtain ⟨T', hT', h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨S + 1, lt_add_one S⟩
  have h3 : (S : ℝ) ≤ M := Sg_le (by linarith)
  refine lt_of_lt_of_le (b := min T' (S + 1)) (lt_min hT' (lt_add_one S)) (le_Sg ?_ ?_)
  · have : (min T' (S + 1) : ℝ≥0) ≤ S + 1 := min_le_right _ _
    have h4 : ((min T' (S + 1) : ℝ≥0) : ℝ) ≤ S + 1 := by exact_mod_cast this
    linarith
  · intro s hs
    rcases lt_or_ge s S with hsS | hsS
    · linarith [h.Sbd hw hM hsS.le]
    · exact h2 ⟨hsS, hs.trans_le (min_le_left _ _)⟩

/-- The exit times exhaust the path. -/
theorem Pre.exhaust (h : Pre P F X w G Wb e) (hw : w.legal) (ω : Ω) (T : ℝ≥0) :
    ∃ M₀, ∀ M ≥ M₀, T ≤ Sg X w G Wb e M ω := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (h.Zc hw ω).continuousOn
  refine ⟨max (B + 1) T, fun M hM => le_Sg ((le_max_right _ _).trans hM) fun s hs => ?_⟩
  have h1 := (le_abs_self _).trans (hB s ⟨zero_le, hs.le⟩)
  linarith [(le_max_left _ _).trans hM]

structure Core (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b : ℝ)
    (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) : Prop extends Pre P F X w G Wb e where
  fair1 : ∀ z : ℂ, ∃ c₀ : ℝ, ∀ M, A0 w ≤ M → 200 * M ≤ z.im → ∀ θ : Ω → ℝ≥0,
    ST (nullAugmented F P) θ → (∀ ω, θ ω ≤ Sg X w G Wb e M ω) →
    ∫ ω, Nz (X ω) q w b (θ ω) (Wb ω (θ ω)) (e ω) z ∂P = c₀
  fair2 : ∀ z v : ℂ, 2 < ‖z - v‖ → ∃ c₀ : ℝ, ∀ M, A0 w ≤ M → 200 * M ≤ z.im → 200 * M ≤ v.im →
    ∀ θ : Ω → ℝ≥0, ST (nullAugmented F P) θ → (∀ ω, θ ω ≤ Sg X w G Wb e M ω) →
    ∫ ω, (Nz (X ω) q w b (θ ω) (Wb ω (θ ω)) (e ω) z * Nz (X ω) q w b (θ ω) (Wb ω (θ ω)) (e ω) v +
      greenH (Gf (X ω) (θ ω) z) (Gf (X ω) (θ ω) v)) ∂P = c₀

variable {q b : ℝ} {Mf : ChordMeans Ω}

/-- The mean process is given by the driver at high points. -/
def High (P : Measure Ω) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b : ℝ)
    (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (Mf : ChordMeans Ω) : Prop :=
  ∀ z : ℂ, ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (M : ℝ), 1 ≤ M → (∀ s ≤ t, ‖(X ω).η s‖ ≤ M) → 100 * M ≤ z.im →
    Mb (Mf ω t) z = Nz (X ω) q w b t (Wb ω t) (e ω) z

theorem mass_pos : 0 < mass := GFF.bumpMass_pos

theorem Mb_mul (m : HTest → ℝ) {z : ℂ} (h : closedBall z 1 ⊆ (hWin : Set ℂ)) :
    m (tst z h) = Mb m z * mass := by
  unfold Mb; rw [dif_pos h, div_mul_cancel₀ _ mass_pos.ne']

theorem disj {z v : ℂ} (h : 2 < ‖z - v‖) : Disjoint (closedBall z 1) (closedBall v 1) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]; linarith

theorem green_tst {a : HalfPath} {t : ℝ≥0} (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)
    {z v : ℂ} (hz : 50 * M ≤ z.im) (hv : 50 * M ≤ v.im) (hd : 2 < ‖z - v‖)
    (h1 : closedBall z 1 ⊆ (hWin : Set ℂ)) (h2 : closedBall v 1 ⊆ (hWin : Set ℂ)) :
    greenCov (a.exterior t) (tst z h1) (tst v h2) = greenH (Gf a t z) (Gf a t v) * mass ^ 2 :=
  green_bumps ha (ball_ext ha hM0 hM (by linarith)) (ball_ext ha hM0 hM (by linarith)) (disj hd)

theorem ne_of_two {z v : ℂ} (h : 2 < ‖z - v‖) : z ≠ v := fun h' => by
  rw [h', sub_self, norm_zero] at h; linarith

theorem Pre.NzB (h : Pre P F X w G Wb e) (hw : w.legal) (hq : 0 < q) (hω : ω ∈ G) (hM : A0 w ≤ M)
    {s : ℝ≥0} (hs : s ≤ Sg X w G Wb e M ω) {z : ℂ} (hz : 50 * M ≤ z.im) :
    |Nz (X ω) q w b s (Wb ω s) (e ω) z| ≤ CN q w b M := by
  refine Nz_le (h.val ω hω) hw ((A0_ge w).trans hM) (fun r hr => (h.bd hw hω hM (hr.trans hs)).1) hq
    (h.Wi ω hω s) (h.bd hw hω hM hs).2 hz

theorem Pre.greenB (h : Pre P F X w G Wb e) (hw : w.legal) (hω : ω ∈ G) (hM : A0 w ≤ M)
    {s : ℝ≥0} (hs : s ≤ Sg X w G Wb e M ω) {z v : ℂ} (hz : 50 * M ≤ z.im) (hv : 50 * M ≤ v.im)
    (hzv : 2 < ‖z - v‖) :
    |greenH (Gf (X ω) s z) (Gf (X ω) s v)| ≤ 8 * z.im * v.im / ‖z - v‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := green_le (h.val ω hω) ((A0_ge w).trans hM)
    (fun r hr => (h.bd hw hω hM (hr.trans hs)).1) hz hv (ne_of_two hzv)
  rwa [abs_of_nonneg h1]

/-- **Green brackets give fair expectations.** -/
theorem core_of_green [IsProbabilityMeasure P] (h : Pre P F X w G Wb e) (hw : w.legal) (hq : 0 < q)
    (hH : High P X q w b Wb e Mf) (hg : GreenBrackets P F X Mf) : Core P F X q w b G Wb e := by
  refine { h with fair1 := fun z => ?_, fair2 := fun z v hd => ?_ }
  · by_cases hz1 : 1 < z.im
    · have hb := ball_win hz1
      refine ⟨(∫ ω, Mf ω 0 (tst z hb) ∂P) / mass, fun M hM hz θ hθ hle => ?_⟩
      have hM1 := (A0_ge w).trans hM
      have hη : ∀ ω ∈ G, ∀ s ≤ θ ω, ∀ r ≤ s, ‖(X ω).η r‖ ≤ M := fun ω hω s hs r hr =>
        (h.bd hw hω hM (hr.trans (hs.trans (hle ω)))).1
      have h1 := expect_local (hg.1 (tst z hb)) hθ (C := CN q w b M * mass) (by
        filter_upwards [h.ae] with ω hω
        exact high_lifetime (h.val ω hω) hM1 (hη ω hω _ le_rfl) (by linarith) (by linarith) _ _) (by
        filter_upwards [h.ae, hH z] with ω hω h2 s hs
        rw [Mb_mul (Mf ω _) hb, h2 s M hM1 (hη ω hω s hs) (by linarith), abs_mul, abs_of_pos mass_pos]
        exact mul_le_mul_of_nonneg_right (h.NzB hw hq hω hM (hs.trans (hle ω)) (by linarith)) mass_pos.le)
      rw [← h1, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [h.ae, hH z] with ω hω h2
      rw [Mb_mul (Mf ω _) hb, h2 _ M hM1 (hη ω hω _ le_rfl) (by linarith), mul_div_cancel_right₀ _ mass_pos.ne']
    · exact ⟨0, fun M hM hz => absurd hz (by linarith [(A0_ge w).trans hM])⟩
  · by_cases hz1 : 1 < z.im ∧ 1 < v.im
    · have hb := ball_win hz1.1
      have hb' := ball_win hz1.2
      refine ⟨(∫ ω, (Mf ω 0 (tst z hb) * Mf ω 0 (tst v hb') +
        greenCov ((X ω).exterior 0) (tst z hb) (tst v hb')) ∂P) / mass ^ 2, fun M hM hz hv θ hθ hle => ?_⟩
      have hM1 := (A0_ge w).trans hM
      have hη : ∀ ω ∈ G, ∀ s ≤ θ ω, ∀ r ≤ s, ‖(X ω).η r‖ ≤ M := fun ω hω s hs r hr =>
        (h.bd hw hω hM (hr.trans (hs.trans (hle ω)))).1
      have key : ∀ᵐ ω ∂P, ∀ s ≤ θ ω, Mf ω s (tst z hb) * Mf ω s (tst v hb') +
          greenCov ((X ω).exterior s) (tst z hb) (tst v hb') =
          (Nz (X ω) q w b s (Wb ω s) (e ω) z * Nz (X ω) q w b s (Wb ω s) (e ω) v +
            greenH (Gf (X ω) s z) (Gf (X ω) s v)) * mass ^ 2 := by
        filter_upwards [h.ae, hH z, hH v] with ω hω h2 h3 s hs
        rw [Mb_mul (Mf ω _) hb, Mb_mul (Mf ω _) hb', h2 s M hM1 (hη ω hω s hs) (by linarith),
          h3 s M hM1 (hη ω hω s hs) (by linarith),
          green_tst (h.val ω hω) hM1 (hη ω hω s hs) (by linarith) (by linarith) hd]
        ring
      have h1 := expect_local (hg.2 (tst z hb) (tst v hb')) hθ
        (C := (CN q w b M * CN q w b M + 8 * z.im * v.im / ‖z - v‖ ^ 2) * mass ^ 2) (by
        filter_upwards [h.ae] with ω hω
        exact high_lifetime (h.val ω hω) hM1 (hη ω hω _ le_rfl) (by linarith) (by linarith) _ _) (by
        filter_upwards [h.ae, key] with ω hω h2 s hs
        have hs' := hs.trans (hle ω)
        rw [h2 s hs, abs_mul, abs_of_pos (pow_pos mass_pos 2)]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_
          (h.greenB hw hω hM hs' (by linarith) (by linarith) hd))) (by positivity)
        rw [abs_mul]
        have h4 := h.NzB (q := q) (b := b) hw hq hω hM hs' (z := z) (by linarith)
        have h5 := h.NzB (q := q) (b := b) hw hq hω hM hs' (z := v) (by linarith)
        exact mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4))
      rw [← h1, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [key] with ω h2
      rw [h2 _ le_rfl, mul_div_cancel_right₀ _ (pow_pos mass_pos 2).ne']
    · refine ⟨0, fun M hM hz hv => absurd (⟨?_, ?_⟩ : 1 < z.im ∧ 1 < v.im) hz1⟩ <;>
        linarith [(A0_ge w).trans hM]

theorem greenH_cont {x y : ℝ≥0 → ℂ} {S : Set ℝ≥0} (hx : ContinuousOn x S) (hy : ContinuousOn y S)
    (hxi : ∀ t ∈ S, 0 < (x t).im) (hyi : ∀ t ∈ S, 0 < (y t).im) (hne : ∀ t ∈ S, x t ≠ y t) :
    ContinuousOn (fun t => greenH (x t) (y t)) S := by
  unfold QuantumZipper.greenH
  refine ContinuousOn.sub (ContinuousOn.log ?_ fun t ht => ?_) (ContinuousOn.log ?_ fun t ht => ?_)
  · exact (hx.sub (Complex.continuous_conj.comp_continuousOn hy)).norm
  · refine norm_ne_zero_iff.2 fun h => ?_
    have := congrArg Complex.im h
    simp at this; linarith [hxi t ht, hyi t ht]
  · exact (hx.sub hy).norm
  · exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hne t ht))

/-- **Conditional means and exterior covariance give fair expectations.** -/
theorem core_of_cov [IsProbabilityMeasure P] {hf : Ω → HField} {μ : ℂ → ℝ} (hh : GFF P hf μ)
    (h : Pre P F X w G Wb e) (hw : w.legal) (hq : 0 < q) (hm : IsMeanProcess P F X hf Mf)
    (hc : ExteriorCovariance P F X hf Mf) (hH : High P X q w b Wb e Mf) :
    Core P F X q w b G Wb e := by
  have hL2 : ∀ φ : HTest, MemLp (fun ω => hf ω φ) 2 P := fun φ => by
    have h1 := (hh.2.2.gaussian.hasGaussianLaw_eval φ).memLp_two
    have h2 := h1.add (memLp_const (∫ z, μ z * φ z))
    convert h2 using 1
    funext ω; simp
  have hη : ∀ M, A0 w ≤ M → ∀ ω ∈ G, ∀ t ≤ Sg X w G Wb e (2 * M) ω, ∀ r ≤ t, ‖(X ω).η r‖ ≤ 2 * M :=
    fun M hM ω hω s hs r hr => (h.bd hw hω (by linarith [A0_ge w]) (hr.trans hs)).1
  refine { h with fair1 := fun z => ?_, fair2 := fun z v hd => ?_ }
  · by_cases hz1 : 1 < z.im
    · have hb := ball_win hz1
      refine ⟨(∫ ω, hf ω (tst z hb) ∂P) / mass, fun M hM hz θ hθ hle => ?_⟩
      have hM1 := (A0_ge w).trans hM
      have key : ∀ᵐ ω ∂P, ∀ s ≤ Sg X w G Wb e (2 * M) ω, Mf ω s (tst z hb) =
          Nz (X ω) q w b s (Wb ω s) (e ω) z * mass := by
        filter_upwards [h.ae, hH z] with ω hω h2 s hs
        rw [Mb_mul (Mf ω _) hb, h2 s (2 * M) (by linarith) (hη M hM ω hω s hs) (by linarith)]
      have h1 := expect_cond (F := F) (X := fun t ω => Mf ω t (tst z hb))
        ((hL2 (tst z hb)).integrable one_le_two)
        (h.Sst hw (2 * M)) hθ (fun t => by
          filter_upwards [h.ae, hm t (tst z hb)] with ω hω h2 ht
          exact h2 (tst_survives hb (ball_ext (h.val ω hω) (M := 2 * M) (by linarith)
            (hη M hM ω hω t ht.le) (by linarith))))
        (Eventually.of_forall fun ω => (hle ω).trans_lt (h.lt_double hw hM)) (by
          filter_upwards [h.ae, key] with ω hω h2 t ht
          have h3 := (Nz_cont (q := q) (b := b) (h.val ω hω) hw (by linarith : 1 ≤ 2 * M)
            (hη M hM ω hω _ le_rfl) (z := z) (by linarith) (h.Wc ω hω) (e ω)).mul_const mass
          refine ((h3 t ht.le).congr (fun s hs => h2 s hs) (h2 t ht.le)).mono_of_mem_nhdsWithin ?_
          exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht)) (C := CN q w b (2 * M) * mass) (by
          filter_upwards [h.ae, key] with ω hω h2 t ht
          rw [h2 t ht.le, abs_mul, abs_of_pos mass_pos]
          exact mul_le_mul_of_nonneg_right
            (h.NzB hw hq hω (by linarith) ht.le (by linarith)) mass_pos.le)
      rw [← h1, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [key] with ω h2
      rw [h2 _ ((hle ω).trans (h.lt_double hw hM).le), mul_div_cancel_right₀ _ mass_pos.ne']
    · exact ⟨0, fun M hM hz => absurd hz (by linarith [(A0_ge w).trans hM])⟩
  · by_cases hz1 : 1 < z.im ∧ 1 < v.im
    · have hb := ball_win hz1.1
      have hb' := ball_win hz1.2
      refine ⟨(∫ ω, hf ω (tst z hb) * hf ω (tst v hb') ∂P) / mass ^ 2, fun M hM hz hv θ hθ hle => ?_⟩
      have hM1 := (A0_ge w).trans hM
      have key : ∀ᵐ ω ∂P, ∀ s ≤ Sg X w G Wb e (2 * M) ω, Mf ω s (tst z hb) * Mf ω s (tst v hb') +
          greenCov ((X ω).exterior s) (tst z hb) (tst v hb') =
          (Nz (X ω) q w b s (Wb ω s) (e ω) z * Nz (X ω) q w b s (Wb ω s) (e ω) v +
            greenH (Gf (X ω) s z) (Gf (X ω) s v)) * mass ^ 2 := by
        filter_upwards [h.ae, hH z, hH v] with ω hω h2 h3 s hs
        rw [Mb_mul (Mf ω _) hb, Mb_mul (Mf ω _) hb', h2 s (2 * M) (by linarith) (hη M hM ω hω s hs) (by linarith),
          h3 s (2 * M) (by linarith) (hη M hM ω hω s hs) (by linarith),
          green_tst (h.val ω hω) (M := 2 * M) (by linarith) (hη M hM ω hω s hs) (by linarith)
            (by linarith) hd]
        ring
      have h1 := expect_cond (F := F) (X := fun t ω => Mf ω t (tst z hb) * Mf ω t (tst v hb') +
          greenCov ((X ω).exterior t) (tst z hb) (tst v hb'))
        (ξ := fun ω => hf ω (tst z hb) * hf ω (tst v hb'))
        ((hL2 (tst z hb)).integrable_mul (hL2 (tst v hb')))
        (h.Sst hw (2 * M)) hθ (fun t => by
          filter_upwards [h.ae, hc t (tst z hb) (tst v hb')] with ω hω h2 ht
          exact (h2 (tst_survives hb (ball_ext (h.val ω hω) (M := 2 * M) (by linarith)
            (hη M hM ω hω t ht.le) (by linarith))) (tst_survives hb' (ball_ext (h.val ω hω)
              (M := 2 * M) (by linarith) (hη M hM ω hω t ht.le) (by linarith)))).symm)
        (Eventually.of_forall fun ω => (hle ω).trans_lt (h.lt_double hw hM)) (by
          filter_upwards [h.ae, key] with ω hω h2 t ht
          have ha := h.val ω hω
          have hη' := hη M hM ω hω _ le_rfl
          have h3 := Nz_cont (q := q) (b := b) ha hw (by linarith : 1 ≤ 2 * M)
            hη' (z := z) (by linarith) (h.Wc ω hω) (e ω)
          have h4 := Nz_cont (q := q) (b := b) ha hw (by linarith : 1 ≤ 2 * M)
            hη' (z := v) (by linarith) (h.Wc ω hω) (e ω)
          have him : ∀ u : ℂ, 200 * M ≤ u.im → ∀ s ∈ Iic (Sg X w G Wb e (2 * M) ω),
              0 < (Gf (X ω) s u).im := fun u hu s hs => by
            have := im_far' ha (by linarith : 1 ≤ 2 * M) (fun r hr => hη' r (hr.trans hs)) le_rfl
              (z := u) (by linarith)
            linarith
          have h5 := greenH_cont
            (Gf_cont ha (by linarith : 1 ≤ 2 * M) hη' (z := z) (by linarith))
            (Gf_cont ha (by linarith : 1 ≤ 2 * M) hη' (z := v) (by linarith)) (him z hz) (him v hv)
            (fun s hs he => by
              have := sep_far ha (by linarith : 1 ≤ 2 * M) (fun r hr => hη' r (hr.trans hs))
                (z := z) (v := v) (by linarith) (by linarith)
              rw [he, sub_self, norm_zero] at this
              linarith)
          have h6 := ((h3.mul h4).add h5).mul_const (mass ^ 2)
          refine ((h6 t ht.le).congr (fun s hs => h2 s hs) (h2 t ht.le)).mono_of_mem_nhdsWithin ?_
          exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))
        (C := (CN q w b (2 * M) * CN q w b (2 * M) + 8 * z.im * v.im / ‖z - v‖ ^ 2) * mass ^ 2) (by
          filter_upwards [h.ae, key] with ω hω h2 t ht
          have hM2 : A0 w ≤ 2 * M := by linarith
          rw [h2 t ht.le, abs_mul, abs_of_pos (pow_pos mass_pos 2)]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_
            (h.greenB hw hω hM2 ht.le (by linarith) (by linarith) hd))) (by positivity)
          rw [abs_mul]
          have h4 := h.NzB (q := q) (b := b) hw hq hω hM2 ht.le (z := z) (by linarith)
          have h5 := h.NzB (q := q) (b := b) hw hq hω hM2 ht.le (z := v) (by linarith)
          exact mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4))
      rw [← h1, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [key] with ω h2
      rw [h2 _ ((hle ω).trans (h.lt_double hw hM).le), mul_div_cancel_right₀ _ (pow_pos mass_pos 2).ne']
    · refine ⟨0, fun M hM hz hv => absurd (⟨?_, ?_⟩ : 1 < z.im ∧ 1 < v.im) hz1⟩ <;>
        linarith [(A0_ge w).trans hM]

end IGBlueprint.Lib.N29_4Fin
