import IGBlueprint.Lib.N63_3FinBGrm
import IGBlueprint.Lib.N63_3FinRun
import IGBlueprint.Lib.N63_1FinRfl

/-!
# Node 63.3: two launches at one point, seen through their charts

`M` is a chart of the half-plane (`N63_1Fin.Inc`). `Bk P t₀ M s`: the past of the curve `P` at the time `t₀` lies along the line of `M` at `0`, on the side
against `s`. `Fw M s p₀`: on the side `s` the line of `M` at `0` goes to the line beyond `p₀`. `off_past`: near `0` the chart is off the past.
`out_start`: two launches whose charts differ by a real germ run together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

variable {M M₁ M₂ : SphereMap} {s : Side} {P P' : ℝ → Sph} {t₀ t T : ℝ}

theorem cl_pt {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N4_5.pt_mem_closure_half hz

theorem inc_pt (h : N63_1Fin.Inc M) {z : ℂ} (hz : z ∈ H) : M (pt z) = pt (localCoord M z) ∧ localCoord M z ∈ H := by
  obtain ⟨w, hw, e⟩ := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  have h1 : localCoord M z = w := by show value (M (pt z)) = w; rw [← e]; rfl
  rw [h1]; exact ⟨e.symm, hw⟩

theorem lc_inj (h : N63_1Fin.Inc M) : InjOn (localCoord M) H := fun z hz w hw e => by
  have h1 : M (pt z) = M (pt w) := by rw [(inc_pt h hz).1, (inc_pt h hw).1, e]
  exact OnePoint.coe_injective (h.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

/-- **The line is not in the image of the open half-plane.** -/
theorem inc_bdy (h : N63_1Fin.Inc M) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : M p ∉ M '' half := by
  rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 N29_7Fin.H_open w hw
  have hb : ball w (ε / 2) ⊆ closedBall w (ε / 2) := ball_subset_closedBall
  have hc : closedBall w (ε / 2) ⊆ H := (closedBall_subset_ball (half_lt_self hε)).trans hs
  have ho : IsOpen (localCoord M '' ball w (ε / 2)) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (h.diff.mono (hb.trans hc)) ((lc_inj h).mono (hb.trans hc))
  have ho' : IsOpen (pt '' (localCoord M '' ball w (ε / 2))) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have h1 : pt '' (localCoord M '' ball w (ε / 2)) ∈ 𝓝 (M p) := ho'.mem_nhds ⟨_, ⟨w, mem_ball_self (half_pos hε), rfl⟩, by rw [← e, (inc_pt h hw).1]⟩
  have h2 : (pt '' closedBall w (ε / 2))ᶜ ∈ 𝓝 p := by
    refine (((isCompact_closedBall w (ε / 2)).image OnePoint.continuous_coe).isClosed).isOpen_compl.mem_nhds ?_
    rintro ⟨z, hz, rfl⟩; exact hn ⟨z, hc hz, rfl⟩
  have h3 : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h4 : Tendsto M (𝓝[half] p) (𝓝 (M p)) := (h.cont p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  obtain ⟨q, ⟨h5, h6⟩, h7⟩ := (((h4.eventually h1).and (nhdsWithin_le_nhds h2)).and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨z, hz, rfl⟩, h8⟩ := h5
  rw [← (inc_pt h (hc (hb hz))).1] at h8
  exact h6 ⟨z, hb hz, h.inj ⟨z, hc (hb hz), rfl⟩ h7 h8⟩

theorem inc_real (h : N63_1Fin.Inc M) (x : ℝ) : M (realPt x) ∉ M '' half :=
  inc_bdy h (cl_pt (by simp)) fun ⟨z, hz, e⟩ => by
    rw [show z = (x : ℂ) from OnePoint.coe_injective e] at hz
    exact absurd (show 0 < ((x : ℝ) : ℂ).im from hz) (by simp)

/-- A point of the line of the chart with a value on the line. -/
theorem rl_of (h : N63_1Fin.Inc M) {z : ℂ} (hz : 0 ≤ z.im) {y : ℝ} (e : M (pt z) = realPt y) : z.im = 0 := by
  by_contra h0
  obtain ⟨w, hw, h1⟩ := h.up (show pt z ∈ half from ⟨z, lt_of_le_of_ne hz (Ne.symm h0), rfl⟩)
  have e2 : w = (y : ℂ) := OnePoint.coe_injective (h1.trans e)
  rw [e2] at hw
  exact absurd (show 0 < ((y : ℝ) : ℂ).im from hw) (by simp)

/-- Continuity in the plane. -/
theorem inc_cts (h : N63_1Fin.Inc M) : ContinuousOn (fun z : ℂ => M (pt z)) {z | 0 ≤ z.im} :=
  h.cont.comp OnePoint.continuous_coe.continuousOn fun _ hz => cl_pt hz

/-- The past of `P` at the time `t₀` lies along the line of `M`. -/
def Bk (P : ℝ → Sph) (t₀ : ℝ) (M : SphereMap) (s : Side) : Prop := ∃ ε > 0, ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 ε) ∧ StrictAntiOn ρ (Icc 0 ε) ∧ ρ 0 = t₀ ∧
  ∀ x ∈ Icc 0 ε, M (realPt (-(s.sign * x))) = P (ρ x)

/-- On the side `s` the line of `M` goes to the line beyond `p₀`. -/
def Fw (M : SphereMap) (s : Side) (p₀ : ℝ) : Prop := M (pt 0) = realPt p₀ ∧
  ∃ ε > 0, ∀ x ∈ Ioo 0 ε, ∃ y : ℝ, s.sign * p₀ < s.sign * y ∧ M (realPt (s.sign * x)) = realPt y

/-- A smaller interval. -/
theorem Bk.small (H : Bk P t₀ M s) {a : ℝ} (ha : a < t₀) : ∃ ε > 0, ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 ε) ∧ StrictAntiOn ρ (Icc 0 ε) ∧ ρ 0 = t₀ ∧
    (∀ x ∈ Icc 0 ε, ρ x ∈ Ioc a t₀) ∧ ∀ x ∈ Icc 0 ε, M (realPt (-(s.sign * x))) = P (ρ x) := by
  obtain ⟨ε, hε, ρ, h1, h2, h3, h4⟩ := H
  have i0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have h5 : ∀ᶠ x in 𝓝[Icc 0 ε] (0 : ℝ), a < ρ x := (h1 0 i0).eventually (by rw [h3]; exact lt_mem_nhds ha)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h5)
  have hm : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  have hs : Icc 0 (min ε (δ / 2)) ⊆ Icc 0 ε := Icc_subset_Icc le_rfl (min_le_left _ _)
  refine ⟨_, hm, ρ, h1.mono hs, h2.mono hs, h3, fun x hx => ⟨h6 x ?_ (hs hx), ?_⟩, fun x hx => h4 x (hs hx)⟩
  · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact (hx.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  · rw [← h3]; exact h2.antitoneOn i0 (hs hx) hx.1

/-- **The past of a curve which arrives together with `P`.** -/
theorem Bk.trans (H : Bk P T M s) (h : Inc P P' T t) : Bk P' t M s := by
  obtain ⟨T₀, h0, t₀, φ, A⟩ := h
  obtain ⟨ε, hε, ρ, h1, h2, h3, h4, h5⟩ := H.small h0
  have hm : MapsTo ρ (Icc 0 ε) (Icc T₀ T) := fun x hx => ⟨(h4 x hx).1.le, (h4 x hx).2⟩
  exact ⟨ε, hε, φ ∘ ρ, A.cont.comp h1 hm, A.mono.comp_strictAntiOn h2 hm, by rw [Function.comp, h3, A.hi], fun x hx => by
    rw [h5 x hx, A.eq _ (hm hx)]; rfl⟩

theorem Bk.val (H : Bk P t₀ M s) : M (pt 0) = P t₀ := by
  obtain ⟨ε, hε, ρ, -, -, h3, h4⟩ := H
  have := h4 0 ⟨le_rfl, hε.le⟩
  rw [h3, mul_zero, neg_zero] at this
  rw [← this]; exact congrArg M (congrArg pt Complex.ofReal_zero.symm)

/-- Every late time of the past is on the line of the chart. -/
theorem Bk.onto (H : Bk P t₀ M s) : ∃ a < t₀, ∀ r ∈ Icc a t₀, ∃ x : ℝ, M (realPt x) = P r := by
  obtain ⟨ε, hε, ρ, h1, h2, h3, h4⟩ := H
  refine ⟨ρ ε, by rw [← h3]; exact h2 ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε, fun r hr => ?_⟩
  have h5 := intermediate_value_Icc' hε.le h1
  rw [h3] at h5
  obtain ⟨x, hx, e⟩ := h5 hr
  exact ⟨_, (h4 x hx).trans (by rw [e])⟩

/-- **Near `0` the chart is off the past.** -/
theorem off_past (hM : N63_1Fin.Inc M) (H : Bk P t₀ M s) (hP : ContinuousOn P (Icc 0 t₀)) (hne : ∀ r ∈ Ico 0 t₀, P r ≠ P t₀) :
    ∃ ε > 0, ∀ z ∈ IGBlueprint.H, ‖z‖ < ε → ∀ r ∈ Icc 0 t₀, M (pt z) ≠ P r := by
  obtain ⟨a, ha, h1⟩ := H.onto
  have hK : IsCompact (P '' Icc 0 a) := (isCompact_Icc).image_of_continuousOn (hP.mono (Icc_subset_Icc le_rfl ha.le))
  have h2 : M (pt 0) ∉ P '' Icc 0 a := by
    rintro ⟨r, hr, e⟩
    exact hne r ⟨hr.1, hr.2.trans_lt ha⟩ (e.trans H.val)
  have h3 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ), M (pt z) ∉ P '' Icc 0 a :=
    (inc_cts hM 0 (by simp)).eventually (hK.isClosed.isOpen_compl.mem_nhds h2)
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h3)
  refine ⟨ε, hε, fun z hz hlt r hr e => ?_⟩
  rcases le_or_gt a r with h | h
  · obtain ⟨x, hx⟩ := h1 r ⟨h, hr.2⟩
    exact inc_real hM x ⟨_, ⟨z, hz, rfl⟩, e.trans hx.symm⟩
  · exact h4 z (by rwa [mem_ball_zero_iff]) (show 0 ≤ z.im from le_of_lt hz) ⟨r, ⟨hr.1, h.le⟩, e.symm⟩

/-- The closed half disc. -/
theorem base_cl {R : ℝ} : {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < R} ⊆ closure (halfDisk R) := fun z hz => by
  have h1 : z ∈ closure H := N29_7Fin.mem_clH.2 hz.1
  have h2 : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hz.2)
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem hU h2)
  exact ⟨w, h3, h5, h4⟩

variable {G : ℂ → ℂ} {R : ℝ}

theorem Gm.im (h : Gm G R) {z : ℂ} (hz : 0 ≤ z.im) (hR : ‖z‖ < R) : 0 ≤ (G z).im := by
  rcases hz.eq_or_lt with h0 | h0
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
    rw [e] at hR ⊢
    rw [Complex.norm_real, Real.norm_eq_abs] at hR
    exact (h.real _ hR).1.ge
  · exact le_of_lt (h.up ⟨h0, by rwa [mem_ball_zero_iff]⟩)

/-- The relation between the charts holds on the line, too. -/
theorem rel_base (h₁ : N63_1Fin.Inc M₁) {N : ℂ → Sph} (h₂ : ContinuousOn N {z | 0 ≤ z.im}) (H : Gm G R)
    (hF : ∀ z ∈ halfDisk R, M₁ (pt z) = N (G z)) {z : ℂ} (hz : 0 ≤ z.im) (hR : ‖z‖ < R) : M₁ (pt z) = N (G z) := by
  have h1 : EqOn (fun z : ℂ => M₁ (pt z)) (fun z => N (G z)) {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < R} := by
    refine EqOn.of_subset_closure (s := halfDisk R) hF ((inc_cts h₁).mono fun z hz => hz.1) (h₂.comp (H.diff.continuousOn.mono fun z hz => ?_) fun z hz => ?_)
      (fun z hz => ⟨le_of_lt hz.1, by simpa using hz.2⟩) base_cl
    · rw [mem_ball_zero_iff]; exact hz.2
    · exact H.im hz.1 hz.2
  exact h1 ⟨hz, hR⟩

variable {k φ q : ℝ} {S : Set Sample} {U : Window} {O : SphereMap} {h : Fld U} {w₁ w₂ : Word} {c₁ c₂ : Curve} {g₁ g₂ : HField}

/-- **Two launches whose charts differ by a real germ.** -/
theorem out_start (hk : flowing k) (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) (I₁ : N63_1Fin.Inc M₁) (I₂ : N63_1Fin.Inc M₂)
    (h₁ : (w₁, (c₁, g₁)) ∈ S) (h₂ : (w₂, (c₂, g₂)) ∈ S) (a₁ : w₁.cum s 0 = q) (b₁ : w₁.cum s.opp 0 = 0) (a₂ : w₂.cum s 0 = q) (b₂ : w₂.cum s.opp 0 = 0)
    (r₁ : Rdg (chi k) φ (localCoord (O ∘ M₁)) g₁ h) (r₂ : Rdg (chi k) φ (localCoord (O ∘ M₂)) g₂ h) (H : Gm G R)
    (hF : ∀ z ∈ halfDisk R, M₁ (pt z) = M₂ (pt (G z))) : Out (fun u => M₁ (c₁.run u)) (fun u => M₂ (c₂.run u)) 0 0 := by
  obtain ⟨t₁, ht₁, σ, σ0, σc, σm, -, σa⟩ := two_go hk hR hRd h₁ h₂ a₁ b₁ a₂ b₂ r₁ r₂ H fun z hz => by
    show value (O (M₁ (pt z))) = value (O (M₂ (pt (G z))))
    rw [hF z hz]
  refine ⟨t₁, ht₁.1, σ t₁, σ, σc, σm, σ0, rfl, fun u hu => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := σa u hu
  rw [z3, z4]
  exact rel_base I₁ (N := fun z => M₂ (pt z)) (inc_cts I₂) H hF z1 z2

end IGBlueprint.Lib.N63_3Fin
