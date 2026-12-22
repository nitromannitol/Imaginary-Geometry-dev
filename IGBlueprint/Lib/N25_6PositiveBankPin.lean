import IGBlueprint.Lib.N25_6AbsoluteBankTrack
import IGBlueprint.Lib.N25_6CollarPhaseOrder
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The positive side of the normalized lift follows from the
reflected derivative at the launch, even with coincident marks. -/
theorem launch_argument_positive {g G : ℂ→ℂ} {δ θ : ℂ→ℝ}
    {r W : ℝ} (hr : 0<r) (hgi : InjOn g H) (hgm : MapsTo g H (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 r)) (hGe : EqOn G g (ball 0 r∩H))
    (hGr : ∀ w∈ball 0 r,w.im=0→‖G w‖=1)
    (hδ : ContinuousOn δ H) (hδa : ∀ w∈H,ArgOf (δ w) (g w))
    (hθ : Lift H g θ) (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 W)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), W < limUnder (𝓝[H] (t:ℂ)) δ := by
  obtain ⟨ε,hε,hεr,a,b,ha,hb,hArgs,hL⟩ :=
    local_bank_angle_read (x:=0) (by simpa using hr) hgi hgm
      (by simpa using hG) (by simpa using hGe) (by simpa using hGr) hδ hδa hθ
  have hSub : ball (0:ℂ) ε⊆ball 0 r := ball_subset_ball hεr
  have hGm : MapsTo G (ball 0 r∩H) (ball 0 1) := fun w hw=>by rw [hGe hw];exact hgm hw.2
  have hGi : InjOn G (ball 0 r∩H) := fun w hw v hv h=>hgi hw.2 hv.2
    ((hGe hw).symm.trans (h.trans (hGe hv)))
  obtain ⟨d,hd,hder⟩ := disk_angular_derivative_at_zero hr hG hGr hGm hGi
  have hbot (x:ℝ) : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1
    (by change (x:ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp)
  have ha₀ : a 0=W := by
    haveI := hbot 0
    exact tendsto_nhds_unique (by simpa using (hL 0 (by simpa using hε)).1) hδ₀
  have hπ : Real.pi∈Ioo 0 fullTurn := by unfold fullTurn;constructor <;> linarith [Real.pi_pos]
  obtain ⟨ρ,hρ,hρε,hpos,_⟩ := collar_phase_order hε
    (hG.mono hSub) (fun w hw=>hGr w (hSub hw)) hder hd
    (by simpa using ha) ha₀ (fun w hw=>(hArgs w (by simpa using hw)).1) hπ
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  have htB : (t:ℂ)∈ball 0 ε := by
    simpa [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_of_pos ht.1] using ht.2.trans_le hρε
  haveI := hbot t
  rw [((hL t (by simpa using htB)).1).limUnder_eq]
  exact sub_pos.1 (hpos t ht).1

/-- Any positive representative read from a surviving circular
anchor agrees with the continuous normalized argument on the full
right bank at that anchor. -/
theorem positive_bank_pin {g : ℂ→ℂ} {δ : ℂ→ℝ} {L : Filter ℂ} [NeBot L]
    {a b W : ℝ} (ha : a-W∈Ioo 0 fullTurn) (hb : b-W∈Ioo 0 fullTurn)
    (hδ : Tendsto δ L (𝓝 a)) (hg : Tendsto g L (𝓝 (cis b)))
    (hArg : ∀ᶠ w in L,ArgOf (δ w) (g w)) : a=b := by
  have hn : Tendsto (fun w=>‖g w‖) L (𝓝 1) := by
    have h0 := (continuous_norm.tendsto (cis b)).comp hg
    rw [norm_cis] at h0
    exact h0
  have hp := (continuous_ofReal.tendsto (1:ℝ)).comp hn
  have hcis := (N21_2.continuous_cis.tendsto a).comp hδ
  have h := hp.mul hcis
  simp only [Complex.ofReal_one,one_mul] at h
  have he : cis a=cis b := tendsto_nhds_unique (h.congr' (hArg.mono fun w hw=>hw.2.symm)) hg
  exact SectorSeparation.eq_of_cis_eq he
    (by unfold fullTurn at ha hb;linarith [ha.2,hb.1])
    (by unfold fullTurn at ha hb;linarith [ha.1,hb.2])

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Read the normalized angle branch at an old anchor with its
prescribed positive circle representative. -/
theorem normalized_bank_anchor {g : ℂ→ℂ} {δ θ : ℂ→ℝ} {R W a : ℝ}
    (hR : 0<R) (hgi : InjOn g H) (hgm : MapsTo g H (ball 0 1))
    (hδ : ContinuousOn δ H) (hδa : ∀ w∈H,ArgOf (δ w) (g w))
    (hθ : Lift H g θ)
    (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 W))
    (hθ₀ : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (W+Real.pi/2)))
    (hReflect : ∀ x∈Icc 0 R,∃ r>0,∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball (x:ℂ) r)∧EqOn G g (ball (x:ℂ) r∩H)∧
      (∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1))
    (ha : a-W∈Ioo 0 fullTurn)
    (hg : Tendsto g (𝓝[H] (R:ℂ)) (𝓝 (cis a))) :
    Tendsto δ (𝓝[H] (R:ℂ)) (𝓝 a)∧
      Tendsto θ (𝓝[H] (R:ℂ)) (𝓝 (a+Real.pi/2)) := by
  obtain ⟨r,hr,G,hG,hGe,hGr⟩ := hReflect 0 ⟨le_rfl,hR.le⟩
  have hpos := launch_argument_positive hr hgi hgm
    (by simpa using hG) (by simpa using hGe) (by simpa using hGr) hδ hδa hθ hδ₀
  obtain ⟨b,hb,hδb,hθb⟩ := absolute_right_bank_read hgi hgm hR hδ hδa hθ hδ₀ hθ₀ hReflect hpos
  haveI : NeBot (𝓝[H] (R:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1
    (by change (R:ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp)
  have hEq := positive_bank_pin hb ha hδb hg (eventually_of_mem self_mem_nhdsWithin hδa)
  simpa only [hEq] using And.intro hδb hθb

end IGBlueprint.Lib.N25_6
