import IGBlueprint.Lib.N24_3ImageClock
import IGBlueprint.Lib.N22_1CapacityUpper

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1 SphereTopology

/-- The ordinary capacity of an arbitrary compact hull in a radius-R
disk is bounded by R, including hulls with bounded complementary
pockets. The transition inverse is controlled by Schwarz. -/
theorem reciprocal_capacity_le_log_radius {K : Set ℂ} {s R : ℝ}
    {f : SphereMap} (hK : (0:ℂ)∈K) (hf : reciprocalDisk K s f)
    (hR : 0<R) (hKR : K⊆closedBall 0 R) : s≤Real.log R := by
  let A := ball (0:ℂ) R⁻¹
  have hdis : (fun z : ℂ=>invert (pt z)) '' A⊆(pt '' K)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,he⟩
    change pt z=invert (pt w) at he
    by_cases h0 : w=0
    · subst w
      rw [invert_pt_zero] at he
      exact OnePoint.coe_ne_infty _ he
    · rw [invert_pt_of_ne h0] at he
      have he' : z=w⁻¹ := OnePoint.coe_injective he
      have hz' := hKR hz
      rw [he',mem_closedBall,dist_zero_right,norm_inv] at hz'
      have hw' : ‖w‖<R⁻¹ := by simpa [A,mem_ball,dist_zero_right] using hw
      have hp : 0<‖w‖ := norm_pos_iff.2 h0
      have h1 := (inv_le_comm₀ hp hR).1 hz'
      linarith
  have h0 : (0:ℂ)∈A := mem_ball_self (inv_pos.2 hR)
  have hsub := (isPreconnected_ball.image _ continuous_invPt.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem (fun z : ℂ=>invert (pt z)) h0) hdis
  rw [show invert (pt 0)=pole from invert_pt_zero] at hsub
  have hB : A⊆recipChart f '' ball 0 1 := by
    rw [image_recipChart hf hK]
    intro z hz
    exact hsub (mem_image_of_mem _ hz)
  have h := QuantumZipper.CA.Koebe.radius_mul_norm_deriv_le_of_ball_subset_image
    isOpen_ball (differentiableOn_recipChart hf hK) (injOn_recipChart hf hK)
    (mem_ball_self (show (0:ℝ)<1 by norm_num))
    (f:=recipChart f) (ψ:=id) differentiable_id.differentiableOn
    (show MapsTo id (ball (0:ℂ) 1) (closedBall (id 0) 1) from ball_subset_closedBall)
    (inv_pos.2 hR) (by rw [recipChart_zero hf];exact hB)
  rw [deriv_id,norm_one,mul_one,one_mul,
    show deriv (recipChart f) 0=(Real.exp (-s):ℂ) from hf.2.2,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg] at h
  exact (Real.le_log_iff_exp_le hR).2 ((inv_le_inv₀ hR (Real.exp_pos s)).1 h)

/-- Image capacity tends to minus infinity at the regular seed; the
clock therefore has the full past interval, as in the source chart. -/
theorem image_clock_atBot {e : PlaneRay} (he : GoodRay e) {T : ℝ}
    (hg : e.geometricTo T) (W : ℂ ≃ₜ ℂ) (hW : W 0=0) :
    Tendsto (fun s=>hullCapacity ((hullNC e s).map W W.continuous)) atBot atBot := by
  have hlim : Tendsto (W ∘ e.η) atBot (𝓝 0) := by
    rw [←hW]
    exact W.continuous.continuousAt.tendsto.comp he.2
  refine tendsto_atBot.2 fun b=>?_
  obtain ⟨a,ha⟩ := eventually_atBot.1 (hlim.eventually (closedBall_mem_nhds (0:ℂ) (Real.exp_pos b)))
  filter_upwards [eventually_le_atBot a, eventually_le_atBot T] with s hs hsT
  have hsGeo : e.geometricTo s := by
    refine ⟨hg.1,hg.2.1.mono (Iic_subset_Iic.2 hsT),
      hg.2.2.1.mono (Iic_subset_Iic.2 hsT),fun u hu=>?_⟩
    obtain ⟨hx,ht,hc,hstep⟩ := hg.2.2.2 u (hu.trans hsT)
    exact ⟨hx,ht,hc.mono (fun r hr=>hr.trans hsT),fun r hr=>hstep r (hr.trans hsT)⟩
  let K := (hullNC e s).map W W.continuous
  have hExt := image_hull_exterior he hsGeo W hW
  have hKR : (K:Set ℂ)⊆closedBall 0 (Real.exp b) := by
    rw [NonemptyCompacts.coe_map,coe_hullNC he]
    have hS : e.trace s⊆W ⁻¹' closedBall 0 (Real.exp b) := by
      rintro w (rfl|⟨u,hu,rfl⟩)
      · change W 0∈closedBall 0 (Real.exp b)
        rw [hW]
        exact mem_closedBall_self (Real.exp_pos b).le
      · exact ha u (hu.trans hs)
    exact image_subset_iff.2 (closure_minimal hS (isClosed_closedBall.preimage W.continuous))
  have h := reciprocal_capacity_le_log_radius hExt.1
    (reciprocal_hullChart hExt) (Real.exp_pos b) hKR
  rwa [Real.log_exp] at h

end IGBlueprint.Lib.N24_3
