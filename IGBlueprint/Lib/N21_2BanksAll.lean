import IGBlueprint.Lib.N21_2PlaneBank
import IGBlueprint.Lib.N21_3Adm

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3

theorem chartTerm_harmonic (p : Seed) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    Harmonic (e.exterior s) (e.chartTerm p s) := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have ho : IsOpen (e.exterior s) := (points_physicalExterior he s) ▸ (show IsOpen (points (physicalExterior e s)) from (physicalExterior e s).isOpen)
  intro z hz
  have hQ := (extLog_Q_spec hf).1.analyticAt (ho.mem_nhds hz)
  have hL := (extLog_L_spec hf).1.analyticAt (ho.mem_nhds hz)
  unfold PlaneRay.chartTerm
  exact (((((harmonicAt_const_mul hQ.harmonicAt_im _).sub
      (harmonicAt_const_mul hL.harmonicAt_im _)).add
      (harmonicAt_const_mul hQ.harmonicAt_re _)).add (harmonicAt_const _ z)).sub
      (harmonicAt_const _ z))

/-- All physical banks and all real capacity times are obtained from
the weak radial means at a countable sequence of entrance cuts. -/
theorem hasBanks_of_entrance_means (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (hMeans : ∀ n : ℕ, (e.inward (-(n:ℝ))).valid ∧
      ∃ M : ℝ≥0→DiskField,(e.inward (-(n:ℝ))).sealedMeans (e.initial p.ρ (-(n:ℝ))) p.q p.b p.C M ∧
        ∀ φ : DiskTest,Continuous (fun t=>M t φ)) :
    ∀ t : ℝ,e.hasBanks p t := by
  intro t
  have hClosed := isClosed_trace e t (he t).1 (he t).2.2.1
  have hOpen : IsOpen (e.outside t) := hClosed.isOpen_compl
  have hLocal (z : ℂ) (hz : z∈e.outside t) :
      ∃ n : ℕ,∃ u : ℝ≥0,∃ g : ℂ→ℝ,∃ k : ℤ,
        let s : ℝ := -(n:ℝ)
        let r := e.inward s
        s+u=t ∧ z∈e.exterior (s+1) ∧ Harmonic (r.residual u) g ∧
        ∀ w∈e.exterior (s+1)∩e.outside t,
          e.mean p t w=g (e.jCoord s w)+e.chartTerm p s w+(k:ℝ)*p.r ∧
          (w∉e.exterior t→Tendsto (fun v=>e.extMean p v w) (𝓝[<] (e.loss w)) (𝓝 (e.mean p t w))) := by
    have hz0 : z≠0 := fun h=>hz (mem_insert_iff.2 (Or.inl h))
    have hzU : z∈⋃ m,points (entranceWindow m) := by rw [entranceWindow_union];exact hz0
    obtain ⟨m,hm⟩ := mem_iUnion.1 hzU
    obtain ⟨j,hj⟩ := exists_nat_gt (-t)
    let n := max (m+1) j
    let s : ℝ := -(n:ℝ)
    have hst : s ≤ t := by
      have hjn : (j:ℝ) ≤ n := by exact_mod_cast le_max_right (m+1) j
      dsimp [s];linarith
    let u := (t-s).toNNReal
    have hu : s+(u:ℝ)=t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)];ring
    have hsn : s+1 ≤ -(m:ℝ) := by
      have h := (show ((m+1:ℕ):ℝ) ≤ n by exact_mod_cast le_max_left (m+1) j)
      push_cast at h
      dsimp [s];linarith
    have hz' := plane_exterior_antitone e hsn (entranceWindow_subset_exterior he m hm)
    obtain ⟨hv,M,hM,hW⟩ := hMeans n
    have hLive : (u:ℝ≥0∞)<(e.inward s).life := ENNReal.coe_lt_top
    obtain ⟨g,hg,hRep⟩ := (hM u hLive).2.1
    obtain ⟨k,hk⟩ := plane_bank_local p hp he s u hv hM hW hg hRep
    refine ⟨n,u,g,k,hu,hz',hg,?_⟩
    intro w hw
    have hOut : w∈e.outside (s+u) := hu.symm ▸ hw.2
    simpa only [hu] using hk hw.1 hOut
  constructor
  · intro z hz
    obtain ⟨n,u,g,k,hu,hz',hg,hEq⟩ := hLocal z hz
    let s : ℝ := -(n:ℝ)
    have hV : IsOpen (e.exterior (s+1)) := points_physicalExterior he _ ▸ (show IsOpen (points (physicalExterior e (s+1))) from (physicalExterior e (s+1)).isOpen)
    have hS : IsOpen (e.exterior s) := points_physicalExterior he s ▸ (show IsOpen (points (physicalExterior e s)) from (physicalExterior e s).isOpen)
    have hzs := plane_exterior_antitone e (by linarith : s ≤ s+1) hz'
    have hr : e.jCoord s z∈(e.inward s).residual u :=
      (exterior_outside_iff_residual he s u hzs).1 (hu.symm ▸ hz)
    have hValid := (hMeans n).1
    have hO := (radial_residual_open hValid (show (u:ℝ≥0∞)<(e.inward s).life from ENNReal.coe_lt_top)).1
    have hf := ((he s).2.2.2 s le_rfl).2.1.1
    have hJ := (differentiableOn_jCoord hf).analyticAt (hS.mem_nhds hzs)
    have hh := ((harmonicAt_comp hO hg hJ hr).add (chartTerm_harmonic p he s z hzs)).add (harmonicAt_const ((k:ℝ)*p.r) z)
    apply (harmonicAt_congr_nhds (f₁:=fun w=>g (e.jCoord s w)+e.chartTerm p s w+(k:ℝ)*p.r) (f₂:=e.mean p t) ?_).1 hh
    filter_upwards [(hV.inter hOpen).mem_nhds ⟨hz',hz⟩] with w hw
    exact (hEq w hw).1.symm
  · intro z hz
    obtain ⟨n,u,g,k,hu,hz',hg,hEq⟩ := hLocal z hz.1
    exact (hEq z ⟨hz',hz.1⟩).2 hz.2

end IGBlueprint.Lib.N21_2
