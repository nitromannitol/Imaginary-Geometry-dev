import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N5_2PocketProfile
import IGBlueprint.Lib.N5_2FirstBank
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N5_2L

private theorem word_seed_left (d : Steps) (k x : ℝ) : ∃ j : Fin (d.word k x 0).left.length,(d.word k x 0).xL j=0 := by
  have h : 0<InteractingSLE.flowLineNL d.value d.changes x := by unfold InteractingSLE.flowLineNL; omega
  refine ⟨Fin.cast (word_left_length d k x 0).symm ⟨0,h⟩,?_⟩
  rw [word_xL]
  rfl

private theorem word_seed_right (d : Steps) (k x : ℝ) : ∃ j : Fin (d.word k x 0).right.length,(d.word k x 0).xR j=0 := by
  have h : 0<InteractingSLE.flowLineNR d.value d.changes x := by unfold InteractingSLE.flowLineNR; omega
  refine ⟨Fin.cast (word_right_length d k x 0).symm ⟨0,h⟩,?_⟩
  rw [word_xR]
  rfl

/-- The actual recentered pocket word is ready and its chordal graph
has a first open bank hit, with no preceding departure from the genuine
region. This uses the strict base readings only. -/
theorem local_bank_law {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt (v-u))
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum s |z|) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    w.ready ∧ ∀ᵐ l ∂chordal k w,l.start=pt 0 ∧ l.trace⊆closure half ∧ pole∉l.trace ∧
      ∃ t∈Ioc (0:ℝ) 1,translate (x:ℂ) (l.run t)∈p.side.opp.physicalRay ∧
        ∀ r∈Ico 0 t,translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay := by
  intro d w
  have hw : w.ordered := word_ordered d k x 0
  have hcrit : crit k < -2 := by unfold crit; linarith [hk.2]
  have hfinish (l : Curve) (hf : l.finish≠pole) (hi : (value l.finish).im=0) :
      translate (x:ℂ) l.finish=realPt ((value l.finish).re+x) := by
    rw [←N17_2Chart.pt_value hf]
    change pt (value l.finish+(x:ℂ))=pt (((value l.finish).re+x:ℝ):ℂ)
    congr 1
    apply Complex.ext <;> simp [hi]
  cases hs : p.side with
  | left =>
    have hx' : x<0 := N4_5ZI.ray_left hs hx
    obtain ⟨hm,hcut,hprev,hopp⟩ := left_pocket_profile hk.1 hb hp hs hx' h0 hstrict
    have hready : w.ready := N61_1.ready_of hw (fun s=>by cases s with
      | left => exact hopp 0 le_rfl
      | right => exact hprev 0 le_rfl (neg_pos.mpr hx'))
    obtain ⟨j,hj⟩ := word_seed_right d k x
    have hcover : ∃ j : Fin w.right.length,w.xR j< -x := ⟨j,by rw [hj]; linarith⟩
    have havoid := ae_chordal_avoid_right_mark hk hw (neg_pos.mpr hx') hcover (by rw [hcut]; exact hcrit)
    have hland := ae_chordal_landing_right hk hw (neg_pos.mpr hx') hm hcut hprev hopp
    refine ⟨hready,?_⟩
    filter_upwards [N15_1.ae_start_ready hk.1 hready,N3_2.ae_trace hk.1 hw,
      ae_chordal_pole_only_finish hk.1 hw,havoid,hland] with l hstart htrace hpole ha hl
    have hno : pole∉l.trace := fun he=>hl.1 (hpole he)
    have hf : translate (x:ℂ) l.finish∈p.side.opp.physicalRay := by
      rw [hfinish l hl.1 hl.2.1,hs]
      refine ⟨_,?_,rfl⟩
      simp [Side.opp,Side.ray,Side.sign]
      linarith [hl.2.2]
    exact ⟨hstart,htrace,hno,first_bank_hit (by simpa [hs] using hx) hstart htrace hno ha (by simpa [hs] using hf)⟩
  | right =>
    have hx' : 0<x := N4_5ZI.ray_right hs hx
    obtain ⟨hm,hcut,hprev,hopp⟩ := right_pocket_profile hk.1 hb hp hs hx' h0 hstrict
    have hready : w.ready := N61_1.ready_of hw (fun s=>by cases s with
      | left => exact hprev 0 le_rfl hx'
      | right => exact hopp 0 le_rfl)
    obtain ⟨j,hj⟩ := word_seed_left d k x
    have hcover : ∃ j : Fin w.left.length,-w.xL j<x := ⟨j,by rw [hj,neg_zero]; exact hx'⟩
    have havoid := ae_chordal_avoid_left_mark hk hw hx' hcover (by rw [hcut]; exact hcrit)
    have hland := ae_chordal_landing_left hk hw hx' hm hcut hprev hopp
    refine ⟨hready,?_⟩
    filter_upwards [N15_1.ae_start_ready hk.1 hready,N3_2.ae_trace hk.1 hw,
      ae_chordal_pole_only_finish hk.1 hw,havoid,hland] with l hstart htrace hpole ha hl
    have hno : pole∉l.trace := fun he=>hl.1 (hpole he)
    have hf : translate (x:ℂ) l.finish∈p.side.opp.physicalRay := by
      rw [hfinish l hl.1 hl.2.1,hs]
      refine ⟨_,?_,rfl⟩
      simp [Side.opp,Side.ray,Side.sign]
      linarith [hl.2.2]
    exact ⟨hstart,htrace,hno,first_bank_hit (by simpa [hs] using hx) hstart htrace hno ha (by simpa [hs] using hf)⟩

end IGBlueprint.Lib.N5_2
