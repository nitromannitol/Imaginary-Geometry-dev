import IGBlueprint.Lib.N34_4CapArc
import IGBlueprint.Lib.N34_4LateBox

/-! The germ at a late contact (node 34.4). One component `E` of the complement of the two curves
meets every neighbourhood of the contact in a connected set which has both arms and the
continuation of the second line in its closure. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

theorem late_halfDisk_sub : halfDisk 2 ⊆ closure (halfDisk 2) := subset_closure

theorem late_mem_cap {z : ℂ} (h0 : 0 ≤ z.im) (h : ‖z‖ ≤ 2) : z ∈ closure (halfDisk 2) :=
  vt_mem_closure two_pos h0 h

theorem late_germ {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d) {s t : ℝ}
    (hq : (s,t) ∈ a.gateContacts b) {u v : ℝ} (hu : s < u) (hv : t < v) (hau : a.gateArc u)
    (hbv : b.gateArc v) :
    ∃ (E : Set ℂ) (e₀ : ℂ), IsOpen E ∧ IsPreconnected E ∧ e₀ ∈ E ∧
      Disjoint E (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t) ∧
      ∀ N ∈ 𝓝 (a.pos s), ∃ S δ, GermAt a.pos b.pos e.opp.sign s t u v E N S δ := by
  obtain ⟨R, hR, hold, ht, hst, hx1⟩ := hS.cap (s,t) hq
  obtain ⟨-, ⟨x₁, hx₁, rfl⟩, hfx⟩ := hx1
  obtain ⟨hfc, hfi, hfd, hfa, hfb, y, hy, hyv⟩ := cap_chart hR
  obtain ⟨u', β, m, hu', hau', hdis, hA⟩ := cap_halfarc hS hR
  have hinc : R.incoming ∈ Ioo 0 R.finish := hR.2.2.2.2.1
  have hF1 : R.finish < 1 := hR.2.2.2.1.2.1
  dsimp only at hold ht hst hfx
  set f := R.chart.f with hf
  set σ := e.opp.sign with hσ
  set i := R.incoming with hi
  set F := R.finish with hF
  have hσ1 : σ = 1 ∨ σ = -1 := N27_4StageLanding.sign_eq e.opp
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := by
    intro x
    rcases hσ1 with h | h <;> rw [h] <;> ring
  have hσa : ∀ x : ℝ, |σ * x| = |x| := by
    intro x
    rcases hσ1 with h | h <;> rw [h] <;> simp
  have hs0 : 0 < s := hq.1.1
  have hs1 : s < 1 := hq.1.2.1
  have ht0 : 0 < t := hq.2.1.1
  have ht1 : t < 1 := hq.2.1.2.1
  have htm : t ∈ Icc i F := ⟨ht.1, ht.2.le⟩
  have hβK : ∀ x ∈ Icc i F, β x ∈ closure (halfDisk 2) := by
    intro x hx
    refine late_mem_cap (hA.arc.im x hx) ?_
    rcases hx.2.lt_or_eq with h | h
    · exact ((hA.arc.small x ⟨hx.1, h⟩).le).trans one_le_two
    · rw [h, hA.arc.fin]; exact one_le_two
  have hxK : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx =>
    late_mem_cap (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hx₁a : |x₁| < 1 := abs_lt.2 hx₁
  have hβt : β t = (x₁ : ℂ) := by
    refine hfi (hβK t htm) (hxK x₁ (by linarith)) ?_
    rw [hA.val t htm, hfx, hst]
  have hβtre : (β t).re = x₁ := by rw [hβt, ofReal_re]
  have hβtim : (β t).im = 0 := by rw [hβt, ofReal_im]
  set r₁ := σ * x₁ with hr₁
  have hσr : σ * r₁ = x₁ := hσσ x₁
  obtain ⟨hr₁0, hmr⟩ := hA.real t htm hβtim
  rw [hβtre] at hr₁0 hmr
  have hr₁1 : r₁ < 1 := (le_abs_self _).trans_lt (by rwa [hr₁, hσa])
  have hr₁2 : r₁ ∈ Icc (0:ℝ) 2 := ⟨hr₁0.1, by linarith⟩
  have h22 : (2:ℝ) ∈ Icc (0:ℝ) 2 := ⟨two_pos.le, le_rfl⟩
  have haI : Icc R.old u' ⊆ Ico 0 1 := fun x hx =>
    ⟨hR.2.2.1.1.le.trans hx.1, hx.2.trans_lt hau'.2.1⟩
  have hms : m r₁ = s := hS.inja (haI (hA.mmem _ hr₁2)) ⟨hs0.le, hs1⟩ (hmr.trans hst.symm)
  have hs2 : s < m 2 := hms ▸ hA.mmono hr₁2 h22 (by linarith)
  have hm2 : m 2 ≤ u' := (hA.mmem 2 h22).2
  have hca : ContinuousOn a.pos (Icc 0 u) :=
    hS.conta.mono fun x hx => ⟨hx.1, hx.2.trans_lt hau.2.1⟩
  have hcb : ContinuousOn b.pos (Icc 0 v) :=
    hS.contb.mono fun x hx => ⟨hx.1, hx.2.trans_lt hbv.2.1⟩
  -- the far tail of the first line
  set A₀ := a.pos '' Icc (m 2) u with hA₀
  have hA₀c : IsCompact A₀ := isCompact_Icc.image_of_continuousOn
    (hca.mono (Icc_subset_Icc_left (hs0.le.trans hs2.le)))
  have hsA : ∀ l, 0 ≤ l → l < m 2 → a.pos l ∉ A₀ := by
    rintro l h0 hl ⟨x, hx, h⟩
    have h1 : x = l := hS.inja ⟨h0.trans (hl.le.trans hx.1), hx.2.trans_lt hau.2.1⟩
      ⟨h0, hl.trans_le (hm2.trans hau'.2.1.le)⟩ h
    linarith [hx.1]
  set Z := a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t with hZ
  have hZc : IsCompact Z := (isCompact_Icc.image_of_continuousOn hca).union
    (isCompact_Icc.image_of_continuousOn (hcb.mono (Icc_subset_Icc_right hv.le)))
  have hoff : ∀ z ∈ halfDisk 2, z ∉ β '' Icc i t → f z ∉ A₀ → f z ∉ Z := by
    rintro z hz hzβ hzA (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · rcases le_or_gt x u' with h1 | h1
      · exact disjoint_left.1 hdis (mem_image_of_mem f hz) (Or.inl ⟨x, ⟨hx.1, h1⟩, h⟩)
      · exact hzA ⟨x, ⟨hm2.trans h1.le, hx.2⟩, h⟩
    · rcases le_or_gt x i with h1 | h1
      · exact disjoint_left.1 hdis (mem_image_of_mem f hz) (Or.inr ⟨x, ⟨hx.1, h1⟩, h⟩)
      · have hxm : x ∈ Icc i F := ⟨h1.le, hx.2.trans htm.2⟩
        have h2 : β x = z := hfi (hβK x hxm) (subset_closure hz) ((hA.val x hxm).trans h)
        exact hzβ ⟨x, ⟨h1.le, hx.2⟩, h2⟩
  -- the germ in the half-disk
  have hgerm : ∀ N ∈ 𝓝 (a.pos s), ∃ (S' : Set ℂ) (δ₁ : ℝ), 0 < δ₁ ∧ IsPreconnected S' ∧
      S' ⊆ halfDisk 2 ∧ f '' S' ⊆ N ∧ Disjoint (f '' S') Z ∧
      (∀ x : ℝ, 0 ≤ σ * (x - x₁) → |x - x₁| < δ₁ → (x:ℂ) ∈ closure S') ∧
      (∀ x ∈ Icc i F, |x - t| < δ₁ → β x ∈ closure S') ∧
      (t = i → ∀ x : ℝ, |x - x₁| < δ₁ → (x:ℂ) ∈ closure S') := by
    intro N hN
    have h1 : N ∩ A₀ᶜ ∈ 𝓝 (f x₁) := by
      rw [hfx]
      exact inter_mem hN (hA₀c.isClosed.isOpen_compl.mem_nhds (hsA s hs0.le hs2))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1
      ((hfc x₁ (hxK x₁ (by linarith))).preimage_mem_nhdsWithin h1)
    obtain ⟨S', hS1, hS2, hS3, δ₁, hδ₁, hS4, hS5, hS6⟩ :=
      arc_germ hσ1 hA.arc ht.1 ht.2 hβtim (lt_min hε one_pos)
    rw [hβtre] at hS4 hS6
    rw [hβt] at hS2
    have hsub : S' ⊆ halfDisk 2 := by
      intro z hz
      refine ⟨(hS2 hz).1, ?_⟩
      have h3 : ‖z - x₁‖ < 1 := by
        rw [← dist_eq_norm]
        exact (mem_ball.1 (hS2 hz).2).trans_le (min_le_right _ _)
      have h4 : ‖z‖ ≤ ‖z - x₁‖ + ‖(x₁:ℂ)‖ := by
        simpa using norm_add_le (z - x₁) (x₁:ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      rw [mem_ball_zero_iff]
      linarith
    have hN' : ∀ z ∈ S', f z ∈ N ∩ A₀ᶜ := fun z hz =>
      h2 ⟨ball_subset_ball (min_le_left _ _) (hS2 hz).2, subset_closure (hsub hz)⟩
    refine ⟨S', δ₁, hδ₁, hS1, hsub, ?_, ?_, hS4, hS5, hS6⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hN' z hz).1
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hoff z (hsub hz) (disjoint_left.1 hS3 hz) (hN' z hz).2
  -- the half-line ahead of the contact is off the arc
  have hahead : ∀ r₂ : ℝ, r₁ < r₂ → ((σ * r₂ : ℝ) : ℂ) ∉ β '' Icc i t := by
    rintro r₂ hr₂ ⟨q, hq', h⟩
    have h1 : (β q).re = σ * r₂ := by rw [h, ofReal_re]
    have h2 : (β q).im = 0 := by rw [h, ofReal_im]
    have hqm : q ∈ Icc i F := ⟨hq'.1, hq'.2.trans htm.2⟩
    rcases hq'.2.lt_or_eq with hlt | heq
    · have h3 := hA.arc.order q hqm t htm hlt h2 hβtim
      rw [h1, hσσ, hβtre] at h3
      linarith
    · rw [heq, hβtre] at h1
      have h3 : r₁ = r₂ := by rw [hr₁, h1, hσσ]
      linarith
  -- the component
  obtain ⟨S₀, δ₀, hδ₀, hS₀1, hS₀2, -, hS₀4, hS₀5, -, -⟩ := hgerm univ univ_mem
  obtain ⟨z₀, hz₀⟩ : S₀.Nonempty := by
    rw [← closure_nonempty_iff]
    exact ⟨_, hS₀5 x₁ (by simp) (by simpa using hδ₀)⟩
  have hΩ : IsOpen Zᶜ := hZc.isClosed.isOpen_compl
  have hz₀Z : f z₀ ∈ Zᶜ := disjoint_left.1 hS₀4 (mem_image_of_mem f hz₀)
  refine ⟨connectedComponentIn Zᶜ (f z₀), f z₀, hΩ.connectedComponentIn,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn hz₀Z,
    disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz, ?_⟩
  intro N' hN'
  obtain ⟨N, hNN, hNo, hN⟩ : ∃ N ⊆ N', IsOpen N ∧ N ∈ 𝓝 (a.pos s) :=
    ⟨interior N', interior_subset, isOpen_interior, interior_mem_nhds.2 hN'⟩
  obtain ⟨S₁, δ₁, hδ₁, hS₁1, hS₁2, hS₁3, hS₁4, hS₁5, hS₁6, hS₁7⟩ := hgerm N hN
  obtain ⟨δa, hδa, hNa⟩ : ∃ δa > (0:ℝ), ∀ x, |x - s| < δa → a.pos x ∈ N := by
    have h1 : ContinuousAt a.pos s := hS.conta.continuousAt (Ico_mem_nhds hs0 hs1)
    obtain ⟨δa, hδa, h2⟩ := Metric.mem_nhds_iff.1 (h1.preimage_mem_nhds hN)
    exact ⟨δa, hδa, fun x hx => h2 (by rwa [mem_ball, Real.dist_eq])⟩
  obtain ⟨δb, hδb, hNb⟩ : ∃ δb > (0:ℝ), ∀ x, |x - t| < δb → b.pos x ∈ N := by
    have h1 : ContinuousAt b.pos t := hS.contb.continuousAt (Ico_mem_nhds ht0 ht1)
    have h3 : N ∈ 𝓝 (b.pos t) := hst ▸ hN
    obtain ⟨δb, hδb, h2⟩ := Metric.mem_nhds_iff.1 (h1.preimage_mem_nhds h3)
    exact ⟨δb, hδb, fun x hx => h2 (by rwa [mem_ball, Real.dist_eq])⟩
  obtain ⟨δ₃, hδ₃, hyb⟩ : ∃ δ₃ > (0:ℝ), ∀ x, i - δ₃ < x → x < i →
      f (y x) = b.pos x ∧ |y x| < δ₁ := by
    have h1 : ∀ᶠ x in 𝓝[<] i, |y x| < δ₁ := by
      have h2 := hy.abs
      rw [abs_zero] at h2
      exact h2.eventually (Iio_mem_nhds hδ₁)
    obtain ⟨δ₃, hδ₃, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hyv.and h1)
    refine ⟨δ₃, hδ₃, fun x hx1 hx2 => h2 ⟨?_, hx2⟩⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨δ₄, hδ₄, hti⟩ : ∃ δ₄ > (0:ℝ), t ≠ i → δ₄ ≤ t - i := by
    by_cases h : t = i
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · exact ⟨t - i, sub_pos.2 (lt_of_le_of_ne ht.1 (Ne.symm h)), fun _ => le_rfl⟩
  set r₃ := r₁ + min (min δ₀ δ₁) 1 / 2 with hr₃
  have hmin : 0 < min (min δ₀ δ₁) 1 := lt_min (lt_min hδ₀ hδ₁) one_pos
  have hr₃0 : r₃ - r₁ < δ₀ := by
    have h1 : min (min δ₀ δ₁) 1 ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    rw [hr₃]; linarith
  have hr₃1 : r₃ - r₁ < δ₁ := by
    have h1 : min (min δ₀ δ₁) 1 ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    rw [hr₃]; linarith
  have hr₃2 : r₃ < 2 := by
    have h1 : min (min δ₀ δ₁) 1 ≤ 1 := min_le_right _ _
    rw [hr₃]; linarith
  have hr₁₃ : r₁ < r₃ := by rw [hr₃]; linarith
  have hr₃m : r₃ ∈ Icc (0:ℝ) 2 := ⟨hr₁2.1.trans hr₁₃.le, hr₃2.le⟩
  have hs3 : s < m r₃ := hms ▸ hA.mmono hr₁2 hr₃m hr₁₃
  -- the size
  obtain ⟨δ, ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, ⟨h9, h10⟩, hF⟩, h11⟩ :
      ∃ δ : ℝ, ((((0 < δ ∧ δ < s) ∧ δ < u - s ∧ δ < t) ∧ (δ < v - t ∧ δ < δ₁) ∧ δ < δa ∧ δ < δb) ∧
        (δ < δ₃ ∧ δ < δ₄) ∧ δ < F - t) ∧ δ < m r₃ - s := by
    have hE : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < c := fun c hc =>
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    have h0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := eventually_mem_nhdsWithin
    exact ((((((h0.and (hE _ hs0)).and ((hE _ (sub_pos.2 hu)).and (hE _ ht0))).and
      (((hE _ (sub_pos.2 hv)).and (hE _ hδ₁)).and ((hE _ hδa).and (hE _ hδb)))).and
      (((hE _ hδ₃).and (hE _ hδ₄)).and (hE _ (sub_pos.2 ht.2))))).and
      (hE _ (sub_pos.2 hs3))).exists
  -- a point ahead of the contact
  obtain ⟨r₄, hr₄, hr₄₃, hmr₄⟩ : ∃ r₄, r₁ < r₄ ∧ r₄ < r₃ ∧ m r₄ < s + δ := by
    have h12 : ∀ᶠ r in 𝓝[>] r₁, m r < s + δ :=
      ((hA.mc r₁ hr₁2).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGT hr₁₃) (Icc_subset_Icc hr₁2.1 hr₃2.le))).eventually
        (Iio_mem_nhds (by rw [hms]; linarith))
    obtain ⟨r₄, h13, h14⟩ := (h12.and (Ioo_mem_nhdsGT hr₁₃)).exists
    exact ⟨r₄, h14.1, h14.2, h13⟩
  set r₂ := (r₁ + r₄) / 2 with hr₂
  have hr₁₂ : r₁ < r₂ := by rw [hr₂]; linarith
  have hr₂₄ : r₂ < r₄ := by rw [hr₂]; linarith
  have hr₂m : r₂ ∈ Icc (0:ℝ) 2 := ⟨hr₁2.1.trans hr₁₂.le, by linarith⟩
  have hr₄m : r₄ ∈ Icc (0:ℝ) 2 := ⟨hr₁2.1.trans hr₄.le, by linarith⟩
  set x₂ := σ * r₂ with hx₂
  have hx₂K : (x₂ : ℂ) ∈ closure (halfDisk 2) :=
    hxK x₂ (by rw [hx₂, hσa, abs_of_nonneg hr₂m.1]; exact hr₂m.2)
  have hfx₂ : f x₂ = a.pos (m r₂) := (hA.mval r₂ hr₂m).symm
  have hm₂s : s < m r₂ := hms ▸ hA.mmono hr₁2 hr₂m hr₁₂
  have hm₂δ : m r₂ < s + δ := (hA.mmono hr₂m hr₄m hr₂₄).trans hmr₄
  obtain ⟨κ₁, hκ₁, hb1⟩ := Metric.isOpen_iff.1
    (isCompact_Icc.image_of_continuousOn (hA.arc.cont.mono (Icc_subset_Icc_right htm.2) :
      ContinuousOn β (Icc i t))).isClosed.isOpen_compl _ (hahead r₂ hr₁₂)
  have hA₂ : a.pos (m r₂) ∈ N ∩ A₀ᶜ :=
    ⟨hNa _ (abs_lt.2 ⟨by linarith, by linarith⟩),
      hsA _ (hs0.le.trans hm₂s.le) (hA.mmono hr₂m h22 (by linarith))⟩
  obtain ⟨κ₂, hκ₂, hb2⟩ := Metric.mem_nhdsWithin_iff.1
    ((hfc x₂ hx₂K).preimage_mem_nhdsWithin (t := N ∩ A₀ᶜ)
      ((hNo.inter hA₀c.isClosed.isOpen_compl).mem_nhds (by rw [hfx₂]; exact hA₂)))
  set κ := min (min κ₁ κ₂) (r₂ - r₁) with hκdef
  have hκ : 0 < κ := lt_min (lt_min hκ₁ hκ₂) (by linarith)
  have hκ1 : κ ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ r₂ - r₁ := min_le_right _ _
  have hκ4 : r₂ - r₁ = r₄ - r₂ := by rw [hr₂]; ring
  have hball2 : ∀ z ∈ ball (x₂:ℂ) κ, ‖z‖ < 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h12 : ‖z‖ ≤ ‖z - x₂‖ + ‖(x₂:ℂ)‖ := by simpa using norm_add_le (z - x₂) (x₂:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, hx₂, hσa, abs_of_nonneg hr₂m.1] at h12
    linarith
  have hT : H ∩ ball (x₂:ℂ) κ ⊆ halfDisk 2 := fun z hz =>
    ⟨hz.1, mem_ball_zero_iff.2 (hball2 z hz.2)⟩
  have hT' : Hbar ∩ ball (x₂:ℂ) κ ⊆ closure (halfDisk 2) := fun z hz =>
    late_mem_cap hz.1 (hball2 z hz.2).le
  have hToff : ∀ z ∈ H ∩ ball (x₂:ℂ) κ, f z ∈ N ∧ f z ∈ Zᶜ := by
    intro z hz
    have h12 : f z ∈ N ∩ A₀ᶜ := hb2 ⟨ball_subset_ball hκ2 hz.2, subset_closure (hT hz)⟩
    exact ⟨h12.1, hoff z (hT hz) (hb1 (ball_subset_ball hκ1 hz.2)) h12.2⟩
  have hmeet : ∀ (S' : Set ℂ) (δ' : ℝ),
      (∀ x : ℝ, 0 ≤ σ * (x - x₁) → |x - x₁| < δ' → (x:ℂ) ∈ closure S') → S' ⊆ halfDisk 2 →
      r₂ - r₁ < δ' → ∃ z ∈ S', z ∈ H ∩ ball (x₂:ℂ) κ := by
    intro S' δ' h12 h13 h14
    have h15 : σ * (x₂ - x₁) = r₂ - r₁ := by rw [mul_sub, hx₂, hσσ]
    have h16 : (x₂:ℂ) ∈ closure S' := h12 x₂ (by rw [h15]; linarith)
      (by rw [← hσa, h15, abs_of_pos (by linarith)]; exact h14)
    obtain ⟨z, hz, h17⟩ := Metric.mem_closure_iff.1 h16 κ hκ
    exact ⟨z, hz, (h13 hz).1, by rwa [mem_ball, dist_comm]⟩
  obtain ⟨z₁, hz₁, hz₁'⟩ := hmeet S₁ δ₁ hS₁5 hS₁2 (by linarith)
  obtain ⟨z₂, hz₂, hz₂'⟩ := hmeet S₀ δ₀ hS₀5 hS₀2 (by linarith)
  have hTc : IsPreconnected (H ∩ ball (x₂:ℂ) κ) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (x₂:ℂ) κ)).isPreconnected
  have hUsub : S₁ ∪ H ∩ ball (x₂:ℂ) κ ⊆ closure (halfDisk 2) :=
    union_subset (hS₁2.trans subset_closure) (hT.trans subset_closure)
  have hSc : IsPreconnected (f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ)) :=
    (hS₁1.union z₁ hz₁ hz₁' hTc).image f (hfc.mono hUsub)
  have hSZ : f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ) ⊆ Zᶜ := by
    rintro _ ⟨z, hz | hz, rfl⟩
    · exact disjoint_left.1 hS₁4 (mem_image_of_mem f hz)
    · exact (hToff z hz).2
  have hSE : f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ) ⊆ connectedComponentIn Zᶜ (f z₀) := by
    have h12 : IsPreconnected (f '' S₀ ∪ f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ)) :=
      IsPreconnected.union (f z₂) (mem_image_of_mem f hz₂) (mem_image_of_mem f (Or.inr hz₂'))
        (hS₀1.image f (hfc.mono (hS₀2.trans subset_closure))) hSc
    exact subset_union_right.trans (h12.subset_connectedComponentIn
      (Or.inl (mem_image_of_mem f hz₀))
      (union_subset (fun w hw => disjoint_left.1 hS₀4 hw) hSZ))
  have hcl : ∀ z ∈ closure S₁, f z ∈ closure (f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ)) := by
    intro z hz
    have h12 : z ∈ closure (halfDisk 2) := closure_mono hS₁2 hz
    exact closure_mono (image_mono subset_union_left)
      (((hfc z h12).mono (hS₁2.trans subset_closure)).mem_closure_image hz)
  refine ⟨f '' (S₁ ∪ H ∩ ball (x₂:ℂ) κ), δ,
    ⟨h1, ⟨h2, by linarith, h4, by linarith⟩, hSc, ?_, ?_, ?_, ?_⟩⟩
  · refine subset_inter ?_ hSE
    rintro _ ⟨z, hz | hz, rfl⟩
    · exact hNN (hS₁3 (mem_image_of_mem f hz))
    · exact hNN (hToff z hz).1
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hNN (hNa x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    · exact hNN (hNb x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hsub13 : Icc r₁ r₃ ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc hr₁2.1 hr₃2.le
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hr₁₃.le (hA.mc.mono hsub13)
        (show x ∈ Icc (m r₁) (m r₃) from ⟨hms ▸ hx.1, by linarith [hx.2]⟩)
      rw [hA.mval r (hsub13 hr)]
      have h15 : σ * (σ * r - x₁) = r - r₁ := by rw [mul_sub, hσσ]
      refine hcl _ (hS₁5 (σ * r) (by rw [h15]; linarith [hr.1]) ?_)
      rw [← hσa, h15, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    · rcases le_or_gt i x with h12 | h12
      · have hxm : x ∈ Icc i F := ⟨h12, by linarith [hx.2]⟩
        rw [← hA.val x hxm]
        exact hcl _ (hS₁6 x hxm ((abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt h6))
      · have hti' : t = i := by
          by_contra hne
          linarith [hti hne, hx.1]
        obtain ⟨h13, h14⟩ := hyb x (by linarith [hx.1]) h12
        have hx0 : x₁ = 0 := by rw [← hβtre, hti', hA.zero, zero_re]
        rw [← h13]
        exact hcl _ (hS₁7 hti' (y x) (by rwa [hx0, sub_zero]))
  · refine ⟨f, x₂, κ, fun x => m (σ * x), hκ, hfd.mono hT, hfc.mono hT', hfi.mono hT',
      image_mono subset_union_right, ?_⟩
    have hrange : ∀ x ∈ Ioo (x₂ - κ) (x₂ + κ), σ * x ∈ Ioo r₁ r₄ := by
      intro x hx
      have h12 : |σ * x - r₂| < κ := by
        have h13 : σ * x - r₂ = σ * (x - x₂) := by rw [mul_sub, hx₂, hσσ]
        rw [h13, hσa, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      rw [abs_lt] at h12
      constructor <;> linarith [h12.1, h12.2]
    have hrm : ∀ x ∈ Ioo (x₂ - κ) (x₂ + κ), σ * x ∈ Icc (0:ℝ) 2 := fun x hx =>
      ⟨hr₁2.1.trans (hrange x hx).1.le, (hrange x hx).2.le.trans hr₄m.2⟩
    intro x hx
    refine ⟨⟨hms ▸ hA.mmono hr₁2 (hrm x hx) (hrange x hx).1,
      (hA.mmono (hrm x hx) hr₄m (hrange x hx).2).trans hmr₄⟩, ?_, fun x' hx' h =>
        hA.mmono (hrm x hx) (hrm x' hx') h⟩
    change f (x:ℂ) = a.pos (m (σ * x))
    rw [hA.mval _ (hrm x hx), hσσ]

end IGBlueprint.Lib.N34_4
