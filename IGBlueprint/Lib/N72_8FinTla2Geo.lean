import IGBlueprint.Lib.N72_8FinTla2Wrd
import IGBlueprint.Lib.N72_8FinTtlRun
import IGBlueprint.Lib.N72_8FinTtlTop
import IGBlueprint.Lib.N4_1RelativeImage
import IGBlueprint.Lib.N62_8FinRdMean

/-!
# Node 72.8, `LapStep`: the real points of the lap

`no_pos`: up to the time `T₁` the lap has contacts with the line at negative points only. `ok_real`: near each real point of `Γ (closed half disc)` the word of the lap has one height on each
side of the root, from a list of numbers less than `λ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N72_8Fin.Tsn (CapSlit)

variable {k d : ℝ} {ℋ : Set ℝ} {w₁ w : Word} {X₁ Y : Stage} {h g : HField} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r q T₁ t t₁ y₀ : ℝ} {ν : ℝ → ℝ}

theorem real_cap {x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ cap r := real_sub (J := {x}) (by rintro _ rfl; exact hx) ⟨x, rfl, rfl⟩

theorem CapS.conv (r : ℝ) : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 r)

/-- Near a point of the base behind the chart covers a half ball. -/
theorem behind_ball (hC : CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    ∃ ρ > 0, H ∩ ball (Γ x) ρ ⊆ Γ '' halfDisk r := by
  set δ := min x (r - x) / 2 with hδ
  have h0 : 0 < min x (r - x) := lt_min hx.1 (by linarith [hx.2])
  have h1 : δ < x := by linarith [min_le_left x (r - x)]
  have h2 : δ < r - x := by linarith [min_le_right x (r - x)]
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  set K : Set ℂ := ball (x : ℂ) δ ∩ {z | 0 ≤ z.im} with hK
  have hKc : K ⊆ cap r := fun z hz => ⟨hz.2, by
    have h3 := mem_ball_iff_norm.1 hz.1
    have h4 : ‖z‖ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le (z - x) (x : ℂ)
    linarith⟩
  have hreal : ∀ z ∈ K, z.im = 0 → (Γ z).im = 0 := fun z hz h3 => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h3)
    have h4 : |(z - x).re| < δ := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz.1)
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h4
    rw [e]; exact (hC.behind _ ⟨by linarith, by linarith⟩).1
  have hKH : ∀ z ∈ K, z ∈ H → z ∈ halfDisk r := fun z hz hz' => ⟨hz', by simpa using (hKc hz).2⟩
  obtain ⟨ε, hε, h5⟩ := N4_1.relative_image_halfball (K := K) (f := Γ) (hC.cont.mono hKc) (hC.inj.mono hKc) (fun z hz => hC.maps (hKH z hz.1 hz.2)) hreal
    (x := x) (show 0 ≤ (x : ℂ).im by simp) (r := δ) (by linarith) (fun z hz => hz) (hC.diff.mono fun z hz => hKH z ⟨hz.1, show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz.2)⟩ hz.2)
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h5 ⟨hz.2, hz.1⟩
  refine ⟨u, hKH u hu (show 0 < u.im from lt_of_le_of_ne hu.2 fun h => ?_), rfl⟩
  exact (show 0 < (Γ u).im from hz.1).ne' (hreal u hu h.symm)

theorem run_zero_of (hX : Nice k w₁ X₁ h) {o : ℝ} (ho : o ∈ Ico (0 : ℝ) 1) (e : X₁.path.run o = pt 0) : o = 0 :=
  hX.inj ho ⟨le_rfl, one_pos⟩ (e.trans hX.start.symm)

/-- **The lap has contacts with the line on the left only.** -/
theorem no_pos (hX : Nice k w₁ X₁ h) (hC : CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν) {o y : ℝ} (ho : o ∈ Ioo 0 T₁) (he : X₁.path.run o = realPt y) : y < 0 := by
  have hr := hC.rad
  have hT := hC.time
  have hoI : o ∈ Ico (0 : ℝ) 1 := ⟨ho.1.le, ho.2.trans hT.2⟩
  have hy0 : y ≠ 0 := fun h => ho.1.ne' (run_zero_of hX hoI (by rw [he, h]; simp [realPt]))
  refine lt_of_le_of_ne (not_lt.1 fun hy => ?_) hy0
  obtain ⟨τ, hτ⟩ := hX.clk
  have hν : ∀ u ∈ Ioo 0 T₁, ∃ x ∈ Ioo (-r) 0, X₁.path.run u = pt (Γ x) := fun u hu => by
    rw [← hC.onto] at hu; obtain ⟨x, hx, rfl⟩ := hu; exact ⟨x, hx, hC.ahead x hx⟩
  -- a small real point behind
  obtain ⟨x₂, hx₂, hx₂y⟩ : ∃ x₂ ∈ Ioo 0 r, (Γ x₂).re < y := by
    have h1 : Tendsto (fun x : ℝ => (Γ x).re) (𝓝[>] 0) (𝓝 0) := by
      have h2 := hC.cont 0 (show (0 : ℂ) ∈ cap r by simpa using real_cap (r := r) (x := 0) ⟨by linarith, hr⟩)
      have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[cap r] 0) := tendsto_nhdsWithin_iff.2
        ⟨(by simpa using Complex.continuous_ofReal.tendsto 0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsGT hr] with x hx using real_cap ⟨by linarith [hx.1], hx.2⟩⟩
      have h4 := (Complex.continuous_re.tendsto _).comp (h2.tendsto.comp h3)
      rwa [hC.zero, Complex.zero_re] at h4
    obtain ⟨x, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hy)).and (Ioo_mem_nhdsGT hr)).exists
    exact ⟨x, h3, h2⟩
  obtain ⟨hb1, hb2, -, -⟩ := hC.behind x₂ hx₂
  set y' := (Γ x₂).re with hy'
  have hΓ2 : Γ x₂ = (y' : ℂ) := Complex.ext (by simp [hy']) (by simp [hb1])
  obtain ⟨ρ, hρ, hball⟩ := behind_ball hC hx₂
  obtain ⟨o', ho', hhalf⟩ := hX.leaves o T₁ ho.1.le ho.2 hT.2
  have ho'I : o' ∈ Ioo 0 T₁ := ⟨ho.1.trans ho'.1, ho'.2⟩
  have ho'1 : o' ∈ Ico (0 : ℝ) 1 := ⟨ho'I.1.le, ho'I.2.trans hT.2⟩
  have hpast : ∀ s ∈ Icc 0 (τ o), ∃ u ∈ Icc 0 o, X₁.path.run u = pt (X₁.η s) := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := hτ.surj s ((ENNReal.coe_le_coe.2 hs.2).trans_lt (hτ.lt o hoI))
    exact ⟨u, ⟨hu.1, (hτ.mono.le_iff_le hu hoI).1 hs.2⟩, hτ.run u hu⟩
  have hrunX : X₁.η (τ o) = (y : ℂ) := OnePoint.coe_injective ((hτ.run o hoI).symm.trans he)
  obtain ⟨x₄, hx₄, he₄⟩ := hν o' ho'I
  have hη4 : X₁.η (τ o') = Γ x₄ := OnePoint.coe_injective ((hτ.run o' ho'1).symm.trans he₄)
  refine no_right hX.reg (t₁ := τ o) (s := τ o') (hτ.mono hoI ho'1 ho'.1) (hτ.lt o' ho'1) hrunX (show 0 < y' from hb2) hx₂y ?_ (U := Γ '' halfDisk r)
    ((CapS.conv r).isPreconnected.image _ (hC.cont.mono half_sub)) ?_ ?_ ?_ ?_ hρ ?_
  · rintro ⟨s, hs, hs'⟩
    obtain ⟨u, hu, hu'⟩ := hpast s hs
    rw [hs'] at hu'
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0, hX.start] at hu'
      have : (0 : ℂ) = (y' : ℂ) := OnePoint.coe_injective hu'
      exact hb2.ne (by exact_mod_cast this)
    · obtain ⟨x, hx, hx'⟩ := hν u ⟨h0, hu.2.trans_lt ho.2⟩
      have h2 : Γ x = Γ x₂ := by rw [hΓ2]; exact OnePoint.coe_injective (hx'.symm.trans hu')
      have h3 : (x : ℂ) = x₂ := hC.inj (real_cap ⟨hx.1, hx.2.trans hr⟩) (real_cap ⟨by linarith [hx₂.1], hx₂.2⟩) h2
      have h4 : x = x₂ := by exact_mod_cast h3
      linarith [hx.2, hx₂.1]
  · rintro _ ⟨z, hz, rfl⟩; exact hC.maps hz
  · rintro _ ⟨z, hz, rfl⟩ ⟨s, hs, hs'⟩
    obtain ⟨u, hu, hu'⟩ := hpast s hs
    exact hC.off z hz u ⟨hu.1, hu.2.trans ho.2.le⟩ (by rw [hu', hs'])
  · rw [hη4]
    rw [he₄] at hhalf
    obtain ⟨z, hz, hz'⟩ := hhalf
    rw [← OnePoint.coe_injective hz']; exact hz
  · rw [hη4]
    have h1 : (x₄ : ℂ) ∈ cap r := real_cap ⟨hx₄.1, hx₄.2.trans hr⟩
    refine (hC.cont x₄ h1).mono half_sub |>.mem_closure_image ?_
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set s := min ε (r - ‖(x₄ : ℂ)‖) / 2 with hs
    have h2 : 0 < min ε (r - ‖(x₄ : ℂ)‖) := lt_min hε (by linarith [h1.2])
    have h3 : ‖((s : ℂ) * Complex.I)‖ = s := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨x₄ + s * Complex.I, ⟨show 0 < ((x₄ : ℂ) + s * Complex.I).im by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; linarith, mem_ball_zero_iff.2 ?_⟩, ?_⟩
    · have := norm_add_le (x₄ : ℂ) (s * Complex.I)
      linarith [min_le_right ε (r - ‖(x₄ : ℂ)‖)]
    · rw [dist_eq_norm, show (x₄ : ℂ) - (x₄ + s * Complex.I) = -(s * Complex.I) by ring, norm_neg, h3]
      linarith [min_le_left ε (r - ‖(x₄ : ℂ)‖)]
  · intro z hz; exact hball ⟨hz.1, by rw [hΓ2]; exact hz.2⟩

/-! ### The good real points -/

/-- The list of heights for the partner. -/
def lst (k : ℝ) (ℋ : Set ℝ) : Set ℝ := insert (-lam k) {η ∈ ℋ | η < lam k}

/-- Near `y` the word has the height `λ` on the right of the root and one height of the list on the left, and no mark but the root. -/
def Ok (k : ℝ) (ℋ : Set ℝ) (w : Word) (y : ℝ) : Prop := ∃ δ > 0, ∃ η ∈ lst k ℋ, ((0 : ℝ) ∈ Ioo (y - δ) (y + δ) → η = -lam k) ∧
  ∀ y' ∈ Ioo (y - δ) (y + δ), (y' ≠ 0 → y' ∉ w.marks) ∧ (0 < y' → w.heights k y' = lam k) ∧ (y' < 0 → w.heights k y' = η)

theorem lst_lt (hk : 0 < k) : ∀ η ∈ lst k ℋ, η < lam k := fun η hη => by
  rcases hη with rfl | h
  · linarith [lam_pos hk]
  · exact h.2

theorem lst_countable (h : ℋ.Countable) : (lst k ℋ).Countable := (h.mono fun _ hx => hx.1).insert _

theorem ok_open : IsOpen {y | Ok k ℋ w y} := by
  refine Metric.isOpen_iff.2 fun y ⟨δ, hδ, η, hη, h1, h2⟩ => ⟨δ / 2, by linarith, fun z hz => ?_⟩
  rw [Real.ball_eq_Ioo] at hz
  have hs : Ioo (z - δ / 2) (z + δ / 2) ⊆ Ioo (y - δ) (y + δ) := Ioo_subset_Ioo (by linarith [hz.1]) (by linarith [hz.2])
  exact ⟨δ / 2, by linarith, η, hη, fun h => h1 (hs h), fun y' hy' => h2 y' (hs hy')⟩

theorem ok_zero (hw : w₁.ordered) (ho : openingWord w₁ = Word.adjacent 0 0) {b : ℝ} (hb : 0 < b) (hr : ∀ y ∈ Ioc 0 b, y ∉ w₁.marks ∧ w₁.heights k y = lam k) :
    Ok k ℋ w₁ 0 := by
  have h0 : w₁.cum .left 0 = 0 := by
    have := congrArg Word.left ho
    simpa [openingWord, Word.adjacent] using this
  have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), w₁.cum .left z = 0 := by
    have := N5_2Fin.eventually_cum w₁ .left 0
    rwa [h0] at this
  have h2 : (w₁.marks \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := ((N5_2Fin.finite_marks _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨u, hu, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  rw [Real.ball_eq_Ioo] at h3
  have hu' : 0 < u := hu
  refine ⟨min (min ε u) b, lt_min (lt_min hε hu') hb, -lam k, Or.inl rfl, fun _ => rfl, fun y hy => ?_⟩
  have a1 : min (min ε u) b ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : min (min ε u) b ≤ u := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : min (min ε u) b ≤ b := min_le_right _ _
  have hm : y ≠ 0 → y ∉ w₁.marks := fun h hh => h3 ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨hh, h⟩
  refine ⟨hm, fun h => (hr y ⟨h, by linarith [hy.2]⟩).2, fun h => ?_⟩
  have h5 : w₁.cum .left |y| = 0 := h4 ⟨abs_pos.2 h.ne, by rw [abs_of_neg h]; linarith [hy.1]⟩
  rw [N62_8Fin.height_at hw k (s := .left) (show 0 < Side.left.sign * y by simp only [Side.sign]; linarith) (hm h.ne), h5]
  simp only [Side.sign]; ring

/-- **The real points of the image of the half disc are good.** -/
theorem ok_real (hk : 0 < k) (hX : Nice k w₁ X₁ h) (hC : CapSlit k d ℋ w₁ X₁ h w Y g Γ a r q T₁ t t₁ y₀ ν) {z : ℂ} (hz : z ∈ cap r) {y : ℝ} (he : Γ z = y) :
    Ok k ℋ w₁ y := by
  have hr := hC.rad
  have hl := lam_pos hk
  have hzim : z.im = 0 := by
    by_contra h0
    have h1 : 0 < (Γ z).im := hC.maps ⟨show 0 < z.im from lt_of_le_of_ne hz.1 (Ne.symm h0), by simpa using hz.2⟩
    rw [he] at h1; simp at h1
  set x := z.re with hx
  have hzx : z = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [hzim])
  have hxr : x ∈ Ioo (-r) r := by
    have := hz.2
    rw [hzx, Complex.norm_real, Real.norm_eq_abs, abs_lt] at this; exact this
  rw [hzx] at he
  rcases lt_trichotomy x 0 with h0 | h0 | h0
  · have hx' : x ∈ Ioo (-r) 0 := ⟨hxr.1, h0⟩
    have ho : ν x ∈ Ioo 0 T₁ := by rw [← hC.onto]; exact ⟨x, hx', rfl⟩
    have hrun : X₁.path.run (ν x) = realPt y := by rw [hC.ahead x hx', he]; rfl
    have hy := no_pos hX hC ho hrun
    obtain ⟨δ, hδ, η, hη, h1⟩ := hC.circ _ ho y hrun
    obtain ⟨h2, h3⟩ := h1 y ⟨by linarith, by linarith⟩
    have hray : y ∈ Side.left.ray := show 0 < Side.left.sign * y by simp only [Side.sign]; linarith
    have h4 := (hX.hit _ ⟨ho.1, ho.2.trans hC.time.2⟩ .left y hray hrun h2).1
    rw [N62_8Fin.height_at hX.ready.1 k hray h2] at h3
    have h5 : η < lam k := by
      rw [← h3]; simp only [Side.sign]; nlinarith
    refine ⟨min δ (-y), lt_min hδ (by linarith), η, Or.inr ⟨hη, h5⟩, fun h => ?_, fun y' hy' => ?_⟩
    · linarith [h.2, min_le_right δ (-y)]
    · have h6 : y' < 0 := by linarith [hy'.2, min_le_right δ (-y)]
      obtain ⟨h7, h8⟩ := h1 y' ⟨by linarith [hy'.1, min_le_left δ (-y)], by linarith [hy'.2, min_le_left δ (-y)]⟩
      exact ⟨fun _ => h7, fun h => absurd h (not_lt.2 h6.le), fun _ => h8⟩
  · have hy : y = 0 := by
      rw [h0, Complex.ofReal_zero, hC.zero] at he; exact_mod_cast he.symm
    obtain ⟨-, h1, -, h2⟩ := hC.behind (r / 2) ⟨by linarith, by linarith⟩
    rw [hy]; exact ok_zero hX.ready.1 hC.opening h1 h2
  · -- a point behind: go a little further
    set x' := (x + r) / 2 with hx'
    have h1 : x < x' := by linarith [hxr.2]
    have h2 : x' < r := by linarith [hxr.2]
    obtain ⟨a1, a2, -, -⟩ := hC.behind x ⟨h0, hxr.2⟩
    obtain ⟨b1, b2, -, b3⟩ := hC.behind x' ⟨h0.trans h1, h2⟩
    have hy : (Γ x).re = y := by rw [he]; simp
    rw [hy] at a2
    have hlt : y < (Γ x').re := by
      by_contra hcon
      have hc : ContinuousOn (fun s : ℝ => (Γ s).re) (Icc 0 x) := Complex.continuous_re.comp_continuousOn
        (hC.cont.comp Complex.continuous_ofReal.continuousOn fun s hs => real_cap ⟨by linarith [hs.1], hs.2.trans_lt hxr.2⟩)
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc h0.le hc ⟨by simpa [hC.zero] using b2.le, by simpa only [hy] using not_lt.1 hcon⟩
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => by
        rw [← h] at hs'; simp only [Complex.ofReal_zero, hC.zero, Complex.zero_re] at hs'; exact b2.ne hs'
      have h3 : Γ s = Γ x' := Complex.ext hs' (by rw [(hC.behind s ⟨hs0, hs.2.trans_lt hxr.2⟩).1, b1])
      have h4 : (s : ℂ) = x' := hC.inj (real_cap ⟨by linarith, hs.2.trans_lt hxr.2⟩) (real_cap ⟨by linarith, h2⟩) h3
      have h5 : s = x' := by exact_mod_cast h4
      linarith [hs.2]
    refine ⟨min y ((Γ x').re - y), lt_min a2 (by linarith), -lam k, Or.inl rfl, fun _ => rfl, fun y' hy' => ?_⟩
    have h6 : 0 < y' := by linarith [hy'.1, min_le_left y ((Γ x').re - y)]
    obtain ⟨h7, h8⟩ := b3 y' ⟨h6, by linarith [hy'.2, min_le_right y ((Γ x').re - y)]⟩
    exact ⟨fun _ => h7, fun _ => h8, fun h => absurd h (not_lt.2 h6.le)⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
