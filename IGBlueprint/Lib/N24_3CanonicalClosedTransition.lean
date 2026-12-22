import IGBlueprint.Lib.N24_3CircleCollarFamily
import IGBlueprint.Lib.N24_3UniformCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N74_1Collar SphereTopology N21_3

/-- The physical disk transition has a unique closed-disk extension,
obtained at the circle from the interior access limit. -/
def closedTransition (T : ℂ→ℂ) (z : ℂ) : ℂ :=
  if z∈D then T z else limUnder (𝓝[D] z) T

theorem closedTransition_eq_reflection {T Ψ : ℂ→ℂ} {r : ℝ}
    (hr : 0< r) (hr1 : r<1)
    (hΨ : DifferentiableOn ℂ Ψ {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (he : EqOn Ψ T (D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}))
    {q : ℂ} (hq : q∈closure D) (hqr : r<‖q‖) :
    closedTransition T q=Ψ q := by
  have hq1 : ‖q‖≤1 := by
    rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at hq
    exact mem_closedBall_zero_iff.1 hq
  let U := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hqU : q∈U := ⟨hqr,hq1.trans_lt ((one_lt_inv₀ hr).2 hr1)⟩
  unfold closedTransition
  split_ifs with hqD
  · exact (he ⟨hqD,hqU⟩).symm
  · letI := mem_closure_iff_nhdsWithin_neBot.1 hq
    apply Tendsto.limUnder_eq
    have hl := (hΨ.differentiableAt (hU.mem_nhds hqU)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=D))
    exact hl.congr' (by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hU.mem_nhds hqU)] with z hzD hzU
      exact he ⟨hzD,hzU⟩)

/-- The exterior half of the canonical reflection is read using
circle inversion, while the interior and circle use physical access. -/
def reflectedTransition (T : ℂ→ℂ) (z : ℂ) : ℂ :=
  if 1<‖z‖ then rf (T (rf z)) else closedTransition T z

theorem reflectedTransition_eq_annulus {T Ψ : ℂ→ℂ} {r : ℝ}
    (hr : 0< r) (hr1 : r<1)
    (hΨ : DifferentiableOn ℂ Ψ {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (he : EqOn Ψ T (D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}))
    (hsign : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},
      (‖z‖<1→‖Ψ z‖<1) ∧ (‖z‖=1→‖Ψ z‖=1) ∧ (1<‖z‖→1<‖Ψ z‖))
    (hne : ∀ z∈D,z≠0→ T z≠0) :
    EqOn (reflectedTransition T) Ψ {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹} := by
  have hΨne (z : ℂ) (hz : r<‖z‖ ∧ ‖z‖< r⁻¹) : Ψ z≠0 := by
    rcases lt_trichotomy ‖z‖ 1 with hl|heq|hg
    · rw [he ⟨mem_ball_zero_iff.2 hl,hz⟩]
      exact hne z (mem_ball_zero_iff.2 hl) (norm_pos_iff.1 (hr.trans hz.1))
    · exact norm_pos_iff.1 (by rw [(hsign z hz).2.1 heq];norm_num)
    · exact norm_pos_iff.1 (zero_lt_one.trans ((hsign z hz).2.2 hg))
  have href := circle_reflection_symmetry hr hr1 hΨ hΨne fun z hz=>by
    exact (hsign z (by rw [Set.mem_setOf_eq,show ‖z‖=1 from hz];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩)).2.1 hz
  intro z hz
  unfold reflectedTransition
  split_ifs with h
  · have hrf : rf z∈{w : ℂ|r<‖w‖ ∧ ‖w‖< r⁻¹} := by
      have hz0 : 0<‖z‖ := zero_lt_one.trans h
      change r<‖rf z‖ ∧ ‖rf z‖< r⁻¹
      rw [norm_rf]
      exact ⟨(lt_inv_comm₀ hr hz0).2 hz.2,
        (inv_lt_inv₀ hz0 hr).2 hz.1⟩
    have hrfD : rf z∈D := mem_ball_zero_iff.2 (by rw [norm_rf];exact inv_lt_one_of_one_lt₀ h)
    rw [←he ⟨hrfD,hrf⟩]
    exact (href z hz).symm
  · exact closedTransition_eq_reflection hr hr1 hΨ he
      (by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero];exact mem_closedBall_zero_iff.2 (le_of_not_gt h)) hz.1

/-- A fixed radial clearance in the source chart supplies a fixed
doubled annulus of analytic extension. The radius is determined only
by the given clearance and is independent of the particular hulls. -/
theorem common_reflected_transition_annulus {r : ℝ} (hr : 0< r) (hr1 : r<1) :
    ∃ R>0,R<1 ∧ ∀ {K L : Set ℂ} {s t : ℝ} {f g : SphereMap}
      (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
      (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
      (W : ℂ≃ₜℂ) (hW : W '' K=L)
      {F : ℂ→ℂ} {O : Set ℂ} (ho : IsOpen O)
      (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
      (hclear : ∀ z∈D,r≤‖z‖→ f (pt z)∈pt '' O)
      {T : ℂ→ℂ} (hTD : MapsTo T D D)
      (hEq : ∀ z∈D,g (pt (T z))=W.onePointCongr (f (pt z))),
      ∃ Ψ : ℂ→ℂ,DifferentiableOn ℂ Ψ {z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹} ∧
        InjOn Ψ {z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹} ∧
        EqOn Ψ T (D∩{z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹}) ∧
        (∀ z∈{z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹},
          (‖z‖<1→‖Ψ z‖<1) ∧ (‖z‖=1→‖Ψ z‖=1) ∧ (1<‖z‖→1<‖Ψ z‖)) ∧
        r≤R := by
  let δ := (1-r)/4
  have hδ : 0<δ := by dsimp [δ];linarith
  obtain ⟨R₀,hR₀,hR₀₁,hann⟩ := exists_annulus_in_full_collar hδ
  let R := max r R₀
  have hR : 0<R := hr.trans_le (le_max_left _ _)
  have hR1 : R<1 := max_lt hr1 hR₀₁
  refine ⟨R,hR,hR1,?_⟩
  intro K L s t f g hK hL hf hg W hW F O ho hFO hWF hclear T hTD hEq
  obtain ⟨T₀,hTc,hT₀D,hEq₀,hd,hne⟩ := actual_reciprocal_transition hK hL hf hg W hW ho hFO hWF
  have hsame : EqOn T₀ T D := by
    intro z hz
    apply OnePoint.coe_injective
    exact hg.1.1.2.2.1.injOn (mem_image_of_mem pt (hT₀D hz)) (mem_image_of_mem pt (hTD hz))
      ((hEq₀ z hz).trans (hEq z hz).symm)
  have hAB : W.onePointCongr '' unboundedComp K=unboundedComp L := by
    rw [←hW]
    exact unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)
  have hsub : D∩V (-Real.pi) Real.pi (2*δ)⊆D\{0}∩(localCoord f)⁻¹' O := by
    intro z hz
    obtain ⟨a,ha⟩ := mem_iUnion.1 hz.2
    obtain ⟨_,hza⟩ := mem_iUnion.1 ha
    have hdist : dist z (cis a)<2*δ := mem_ball.1 hza
    have hnorm : 1-2*δ<‖z‖ := by
      have hh := norm_sub_norm_le (cis a) z
      rw [norm_cis,←dist_eq_norm,dist_comm] at hh
      linarith
    have hzr : r≤‖z‖ := by dsimp [δ] at hnorm;linarith
    obtain ⟨w,hw,he⟩ := hclear z hz.1 hzr
    refine ⟨⟨hz.1,norm_pos_iff.1 (hr.trans_le hzr)⟩,?_⟩
    change localCoord f z∈O
    rw [Hydro.localCoord_pt he.symm]
    exact hw
  obtain ⟨Ψ,hΨ,hΨi,hΨe,hΨsign⟩ := transition_reflected_collar hf.1 hg.1 W.onePointCongr hAB
    hTc hT₀D hEq₀ hδ (hd.mono hsub) (fun z hz=>hne z (hsub hz).1)
  have hRV : {z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹}⊆V (-Real.pi) Real.pi δ := by
    intro z hz
    apply hann
    exact ⟨(le_max_right _ _).trans_lt hz.1,
      hz.2.trans_le ((inv_le_inv₀ hR hR₀).2 (le_max_right _ _))⟩
  exact ⟨Ψ,hΨ.mono hRV,hΨi.mono hRV,fun z hz=>
      (hΨe ⟨hz.1,hRV hz.2⟩).trans (hsame hz.1),
    fun z hz=>hΨsign z (hRV hz),le_max_left _ _⟩

end IGBlueprint.Lib.N24_3
