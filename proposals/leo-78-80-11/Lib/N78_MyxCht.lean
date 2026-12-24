import IGBlueprint.Lib.N78_MyxImg
import IGBlueprint.Lib.N78_MxyMea
import IGBlueprint.Lib.N77_0Dil
import IGBlueprint.Lib.N9_3_OpenImage
import IGBlueprint.Lib.N9_3_CapBank
import IGBlueprint.Lib.N78_MscDat

/-!
# Node 78.1, `ChamberStep` of `cx_mass`: the chart of the last chamber, moved to the lens

`chart_moved`: the chart of the last chamber, read by the cut and taken back by the chart of the lens, extends continuously to the closed half plane, since a
point of the closed lens is known from its point of the plane at `0` and `∞` and from its logarithm elsewhere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myx
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mxh (Rd)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N78_Mym (cel cel_closure cel_strip cel_re)
open IGBlueprint.Lib.N78_Mxy (look look_cont half_compact)

attribute [-instance] IGBlueprint.curveTopology

theorem expPacked_zero {x : Sph} (h : expPacked x = pt 0) : x = pt (-1) := by
  unfold expPacked at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (OnePoint.infty_ne_coe _)
  · exact absurd (OnePoint.coe_injective h) (Complex.exp_ne_zero _)

theorem expPacked_pole {x : Sph} (h : expPacked x = pole) : x = pt 1 := by
  unfold expPacked at h
  split_ifs at h with h1 h2
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact h2
  · exact absurd h (OnePoint.coe_ne_infty _)

theorem look_half {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) : look l (pt z) = pt (Complex.exp (l.liftMap z)) := by
  rw [look, ite_eq_left (show pt z ∈ closure half from subset_closure ⟨z, hz, rfl⟩), E3.Msc.valid_packed hv hz, N77_0.expPacked_packed0]

theorem packed_cont : Continuous packed := N34_4.continuous_packed'

variable {P Q : Passage} {I : AnnularCut} {A B : Curve} {second : Bool} {D₀ : Chamber} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

/-- The point of the strip under a point of the closed half plane. -/
def rd (D₀ : Chamber) (x : Sph) : ℂ := value (D₀.chart x)

section Read
variable (R : Rd I A B second P.pos Q.pos Φ β θ dm y τ)
include R

theorem rd_pt (hD : D₀ ∈ I.disks A second) {x : Sph} (hx : x ∈ closure half) : pt (rd D₀ x) = D₀.chart x := by
  obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.1 (show D₀.chart x ≠ OnePoint.infty from fun h =>
    N78_Mhg.far_pole R.marked R.ord hD (by rw [show pole = _ from h.symm]; exact N79_1Rul.chart_image hD.2.1 ⟨x, hx, rfl⟩))
  unfold rd; rw [← e]; rfl

theorem rd_cl (hD : D₀ ∈ I.disks A second) {x : Sph} (hx : x ∈ closure half) : rd D₀ x ∈ closure (cel D₀) :=
  (cel_closure hD).1 (by rw [rd_pt R hD hx]; exact N79_1Rul.chart_image hD.2.1 ⟨x, hx, rfl⟩)

theorem rd_in (hD : D₀ ∈ I.disks A second) {x : Sph} (hx : x ∈ half) : rd D₀ x ∈ cel D₀ := by
  show pt (rd D₀ x) ∈ D₀.U
  rw [rd_pt R hD (subset_closure hx)]; exact (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo hx

theorem rd_cont (hD : D₀ ∈ I.disks A second) : ContinuousOn (rd D₀) (closure half) :=
  N9_3.continuousOn_value.comp (N79_1Rul.chart_cont hD.2.1) fun x hx h => by
    rw [← rd_pt R hD hx] at h; exact OnePoint.coe_ne_infty _ h

/-- **The chart of the last chamber in the half plane of the lens.** -/
theorem chart_moved (hD : D₀ ∈ I.disks A second) (ha : P.line) {l : Lens} (hl : l.incident P (P.translate 1)) (hL : LiftOK l)
    (hs : Φ '' cel D₀ ⊆ points l.dom) {U : Set ℂ} (hU : IsRegion U) (hUH : U ⊆ H) (him : Φ '' cel D₀ = l.liftMap '' U) :
    ∃ F : SphereMap, Extended F half (pt '' U) ∧ (∀ x ∈ closure half, F x ∈ closure half ∧ look l (F x) = I.logPoint (rd D₀ x)) ∧
      ∀ x ∈ closure half, rd D₀ x ∈ Fine I → l.chart (F x) = packed (Φ (rd D₀ x)) := by
  have hv := hl.1
  have hlook := look_cont ha hl
  have h0 : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : SupercriticalConformalCovariance.IsConformalBijection l.liftMap QuantumZipper.H (points l.dom) := ⟨hL.diff, hL.maps, hL.inj.mono h0, hL.surj⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Function.invFunOn l.liftMap QuantumZipper.H := ⟨_, rfl⟩
  have hgi : ∀ z ∈ H, g (l.liftMap z) = z := fun z hz => by rw [hg]; exact hc.2.injOn.leftInvOn_invFunOn hz
  have hgd : DifferentiableOn ℂ g (points l.dom) := by rw [hg]; exact (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc).1
  have hgH : ∀ p ∈ points l.dom, g p ∈ H ∧ l.liftMap (g p) = p := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := hL.surj hp
    rw [hgi z hz]; exact ⟨hz, rfl⟩
  have hop : ∀ x ∈ half, rd D₀ x ∈ Fine I := fun x hx => N78_FlfFin.open_fine R.marked (cel_strip hD (rd_in R hD hx))
  obtain ⟨G, hG⟩ : ∃ G : SphereMap, G = fun x => pt (g (Φ (rd D₀ x))) := ⟨_, rfl⟩
  have hG1 : ∀ x ∈ half, G x ∈ half ∧ l.chart (G x) = packed (Φ (rd D₀ x)) ∧ look l (G x) = I.logPoint (rd D₀ x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hgH _ (hs ⟨_, rd_in R hD hx, rfl⟩)
    rw [hG]
    refine ⟨⟨_, h1, rfl⟩, ?_, ?_⟩
    · show l.chart (pt (g _)) = _
      rw [E3.Msc.valid_packed hv h1, h2]
    · show look l (pt (g _)) = _
      rw [look_half hv h1, h2, R.exp _ (hop x hx), N78_FlfFin.pt_value (hop x hx).2.2]
  -- the limit at a point of the closed half plane
  have hclu : ∀ x ∈ closure half, ∀ q, MapClusterPt q (𝓝[half] x) G → q ∈ closure half ∧ look l q = I.logPoint (rd D₀ x) ∧
      (rd D₀ x ∈ Fine I → l.chart q = packed (Φ (rd D₀ x))) := by
    intro x hx q hq
    obtain ⟨W, hW, hWq⟩ := mapClusterPt_iff_ultrafilter.1 hq
    have hWh : ∀ᶠ w in (W : Filter Sph), w ∈ half := hW self_mem_nhdsWithin
    have hWc : (W : Filter Sph) ≤ 𝓝[closure half] x := hW.trans (nhdsWithin_mono _ subset_closure)
    have hqc : q ∈ closure half := mem_closure_of_tendsto hWq (hWh.mono fun w hw => (hG1 w hw).1)
    have hWq' : Tendsto G W (𝓝[closure half] q) := tendsto_nhdsWithin_iff.2 ⟨hWq, hWh.mono fun w hw => subset_closure (hG1 w hw).1⟩
    have hrd : Tendsto (rd D₀) W (𝓝 (rd D₀ x)) := (rd_cont R hD x hx).tendsto.mono_left hWc
    refine ⟨hqc, ?_, fun hF => ?_⟩
    · have h1 : Tendsto (fun w => look l (G w)) W (𝓝 (look l q)) := (hlook q hqc).tendsto.comp hWq'
      have h2 : Tendsto (fun w => I.logPoint (rd D₀ w)) W (𝓝 (I.logPoint (rd D₀ x))) :=
        (N78_LshFin.logPoint_cont I R.marked _ (cel_re hD (rd_cl R hD hx))).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hrd, hWh.mono fun w hw => cel_re hD (subset_closure (rd_in R hD hw))⟩)
      exact tendsto_nhds_unique (h1.congr' (hWh.mono fun w hw => (hG1 w hw).2.2)) h2
    · have h1 : Tendsto (fun w => l.chart (G w)) W (𝓝 (l.chart q)) := (hv.2.2.1 q hqc).tendsto.comp hWq'
      have h2 : Tendsto (fun w => packed (Φ (rd D₀ w))) W (𝓝 (packed (Φ (rd D₀ x)))) :=
        (packed_cont.tendsto _).comp ((R.cont _ hF).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hrd, hWh.mono hop⟩))
      exact tendsto_nhds_unique (h1.congr' (hWh.mono fun w hw => (hG1 w hw).2.1)) h2
  have huni : ∀ x ∈ closure half, ∀ q q', MapClusterPt q (𝓝[half] x) G → MapClusterPt q' (𝓝[half] x) G → q = q' := by
    intro x hx q q' h h'
    obtain ⟨a1, a2, a3⟩ := hclu x hx q h
    obtain ⟨b1, b2, b3⟩ := hclu x hx q' h'
    refine hv.2.2.2.1.injOn a1 b1 ?_
    have hE : ∀ r ∈ closure half, look l r = expPacked (l.chart r) := fun r hr => ite_eq_left hr
    rw [hE q a1] at a2
    rw [hE q' b1] at b2
    by_cases e0 : I.logPoint (rd D₀ x) = pt 0
    · rw [expPacked_zero (a2.trans e0), expPacked_zero (b2.trans e0)]
    by_cases e1 : I.logPoint (rd D₀ x) = pole
    · rw [expPacked_pole (a2.trans e1), expPacked_pole (b2.trans e1)]
    have hF : rd D₀ x ∈ Fine I := ⟨cel_re hD (rd_cl R hD hx), e0, e1⟩
    rw [a3 hF, b3 hF]
  have hlim : ∀ x ∈ closure half, ∃ q, Tendsto G (𝓝[half] x) (𝓝 q) := by
    intro x hx
    have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hev : ∀ᶠ w in 𝓝[half] x, G w ∈ closure half := eventually_nhdsWithin_of_forall fun w hw => subset_closure (hG1 w hw).1
    obtain ⟨q, hq, hcq⟩ := half_compact.exists_mapClusterPt_of_frequently hev.frequently
    exact ⟨q, half_compact.tendsto_nhds_of_unique_mapClusterPt hev fun q' _ h' => huni x hx q' q h' hcq⟩
  have hself : ∀ x ∈ half, Tendsto G (𝓝[half] x) (𝓝 (G x)) := by
    intro x hx
    have hxc := subset_closure hx
    obtain ⟨q, hq⟩ := hlim x hxc
    have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
    obtain ⟨a1, -, a3⟩ := hclu x hxc q hq.mapClusterPt
    have : q = G x := hv.2.2.2.1.injOn a1 (subset_closure (hG1 x hx).1) ((a3 (hop x hx)).trans (hG1 x hx).2.1.symm)
    rw [← this]; exact hq
  obtain ⟨F, hFd⟩ : ∃ F, F = extendFrom half G := ⟨_, rfl⟩
  have hFc : ContinuousOn F (closure half) := by rw [hFd]; exact continuousOn_extendFrom subset_rfl hlim
  have hFe : ∀ x ∈ half, F x = G x := fun x hx => by rw [hFd]; exact extendFrom_eq (subset_closure hx) (hself x hx)
  have hFq : ∀ x ∈ closure half, MapClusterPt (F x) (𝓝[half] x) G := fun x hx => by
    have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    obtain ⟨q, hq⟩ := hlim x hx
    rw [hFd, extendFrom_eq hx hq]; exact hq.mapClusterPt
  have hUr : IsRegion (pt '' U) := ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ hU.1, hU.2.image _ OnePoint.continuous_coe.continuousOn⟩
  refine ⟨F, ⟨⟨N9_3.isRegion_half, hUr, ⟨?_, ?_, ?_⟩, hFc.mono subset_closure, ?_⟩, hFc⟩, fun x hx => ⟨(hclu x hx _ (hFq x hx)).1, (hclu x hx _ (hFq x hx)).2.1⟩,
    fun x hx => (hclu x hx _ (hFq x hx)).2.2⟩
  · intro x hx
    rw [hFe x hx, hG]
    obtain ⟨z, hz, e⟩ : Φ (rd D₀ x) ∈ l.liftMap '' U := him ▸ ⟨_, rd_in R hD hx, rfl⟩
    exact ⟨z, hz, by show pt z = pt (g _); rw [← e, hgi z (hUH hz)]⟩
  · intro x hx x' hx' h
    rw [hFe x hx, hFe x' hx'] at h
    have h1 := (hG1 x hx).2.1.symm.trans ((congrArg l.chart h).trans (hG1 x' hx').2.1)
    have h2 : Φ (rd D₀ x) = Φ (rd D₀ x') := by rw [← N29_5.unpack_packed (Φ (rd D₀ x)), h1, N29_5.unpack_packed]
    have h3 := R.inj (cel_strip hD (rd_in R hD hx)) (cel_strip hD (rd_in R hD hx')) h2
    refine N79_1Rul.chart_inj hD.2.1 (subset_closure hx) (subset_closure hx') ?_
    rw [← rd_pt R hD (subset_closure hx), ← rd_pt R hD (subset_closure hx'), h3]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ : l.liftMap z ∈ Φ '' cel D₀ := him ▸ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, ex⟩ := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.surjOn (show pt w ∈ D₀.U from hw)
    refine ⟨x, hx, ?_⟩
    have h1 : rd D₀ x = w := OnePoint.coe_injective ((rd_pt R hD (subset_closure hx)).trans ex)
    rw [hFe x hx, hG]
    show pt (g (Φ (rd D₀ x))) = _
    rw [h1, e, hgi z (hUH hz)]
  · rintro z ⟨z', hz', e⟩ -
    obtain rfl := OnePoint.coe_injective e
    have hxz : pt z' ∈ half := ⟨z', hz', rfl⟩
    have hw := rd_in R hD hxz
    have d1 : DifferentiableAt ℂ (fun z => rd D₀ (pt z)) z' := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.2.2 z' hxz fun h => by
      rw [← rd_pt R hD (subset_closure hxz)] at h; exact OnePoint.coe_ne_infty _ h
    have oS : IsOpen I.openStrip := by
      exact (isOpen_Ioo.preimage Complex.continuous_re)
    have d2 : DifferentiableAt ℂ Φ (rd D₀ (pt z')) := R.diff.differentiableAt (oS.mem_nhds (cel_strip hD hw))
    have d3 : DifferentiableAt ℂ g (Φ (rd D₀ (pt z'))) := hgd.differentiableAt (l.dom.isOpen.mem_nhds (hs ⟨_, hw, rfl⟩))
    have d4 : DifferentiableAt ℂ (fun z => g (Φ (rd D₀ (pt z)))) z' := d3.comp z' (d2.comp z' d1)
    refine d4.congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with v hv
    show value (F (pt v)) = _
    rw [hFe _ ⟨v, hv, rfl⟩, hG]; rfl

end Read
end IGBlueprint.Lib.N78_Myx
