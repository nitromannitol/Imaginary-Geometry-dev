import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import InteractingSLE.Spec.Restart.FlowStopIdentLLCut
import InteractingSLE.Spec.Sec2.T2426Cert

/-! Nonzero vertices after a connector come from genuine previous
vertices. A still-live real point lies strictly beyond all previously
visited real points on its side. The live forward flow preserves their
strict real order. -/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PhysicalMarks

open InteractingSLE.Restart.FlowStopIdentLL Certify2426 MartChar.RealFlow

/-- The marked root and actual jump candidates are the only possible
physical images of marks in a rooted step word. -/
theorem word_mark_physical {b : Steps} {k x θ r : ℝ}
    (hr : r∈(b.word k x θ).marks) : x+r∈insert x (b.changes:Set ℝ) := by
  rw [N42_1WordField.word_marks] at hr
  unfold forceJumpSet at hr
  rcases hr with hr|⟨i,rfl⟩|⟨j,rfl⟩
  · simp [hr]
  · simpa only [Set.mem_insert_iff,Finset.mem_insert,Finset.mem_coe] using physical_flowLineXL_mem b.value b.changes x i
  · simpa only [Set.mem_insert_iff,Finset.mem_insert,Finset.mem_coe] using physical_flowLineXR_mem b.value b.changes x j

/-- Recomputing a word after a connector may discard redundant labels;
any retained nonzero vertex still originates from a previous mark. -/
theorem connector_mark_physical {w : Word} {k x r : ℝ}
    (hr : r∈(w.atNewRoot k x).marks) (hn : r≠0) : x+r∈w.marks := by
  let b := N7_1H.stepsOf k w
  have he : w.atNewRoot k x=b.word k x 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  rw [he] at hr
  have h := word_mark_physical hr
  rw [mem_insert_iff] at h
  have hx : x+r≠x := by intro he; apply hn; linarith
  have hm := h.resolve_left hx
  change x+r∈(N7_1H.marksF w:Set ℝ) at hm
  rwa [N7_1H.coe_marksF] at hm

/-- Every real point alive on an outward ray lies strictly beyond every
visit to that ray through the closed horizon. -/
theorem alive_beyond_records {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u)
    (hvisit : (y:ℂ)∈a.track T) : |y| < |x| := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  by_contra hle
  have habs : |x| ≤ |y| := le_of_not_gt hle
  have hex : ∃ v, IsForwardSol W (y:ℂ) T v := by
    cases s with
    | right =>
      have hx' : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hy' : 0<y := by simpa [Side.ray,Side.sign] using hy
      rw [abs_of_pos hx',abs_of_pos hy'] at habs
      have hxa := (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<x)).1 ⟨u,hu⟩
      exact (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<y)).2 (hxa.of_le hWc habs T.coe_nonneg)
    | left =>
      have hx' : x<0 := by simpa [Side.ray,Side.sign] using hx
      have hy' : y<0 := by simpa [Side.ray,Side.sign] using hy
      rw [abs_of_neg hx',abs_of_neg hy'] at habs
      have hxneg : (fun r => -W r) 0 < -x := by change -W 0 < _; rw [hz]; linarith
      have hyneg : (fun r => -W r) 0 < -y := by change -W 0 < _; rw [hz]; linarith
      have hxa := (exists_isForwardSol_iff_alive hWc.neg hxneg).1
        ((Certify2426.exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
      exact (Certify2426.exists_isForwardSol_neg_iff (W:=W)).2
        ((exists_isForwardSol_iff_alive hWc.neg hyneg).2 (hxa.of_le hWc.neg habs T.coe_nonneg))
  obtain ⟨v,hv⟩ := hex
  have hy0 : (y:ℂ)≠0 := by cases s <;> simp [Side.ray,Side.sign] at hy ⊢ <;> linarith
  exact N42_1NewBank.alive_off_track hg hW h0 hTl hy0 hv hvisit

/-- Among two surviving points on the same ray the centered real forward
flow preserves the strict order away from the root. -/
theorem forward_real_order {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    {u v : ℝ → ℂ} (hu : IsForwardSol W (x:ℂ) T u) (hv : IsForwardSol W (y:ℂ) T v)
    (hxy : |x| < |y|) : s.sign*(u T).re < s.sign*(v T).re := by
  have hfu := fwdMap_eq_of_isForwardSol hW hu ⟨hT,le_rfl⟩
  have hfv := fwdMap_eq_of_isForwardSol hW hv ⟨hT,le_rfl⟩
  rw [←hfu,←hfv]
  cases s with
  | right =>
    have hx' : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hy' : 0<y := by simpa [Side.ray,Side.sign] using hy
    rw [abs_of_pos hx',abs_of_pos hy'] at hxy
    have hxa := (exists_isForwardSol_iff_alive hW (by rwa [h0] : W 0<x)).1 ⟨u,hu⟩
    rw [re_fwdMap_eq_cflow hW (by rwa [h0] : W 0<x) hT ⟨u,hu⟩,
      re_fwdMap_eq_cflow hW (by rwa [h0] : W 0<y) hT ⟨v,hv⟩]
    simpa [Side.sign] using (cflow_lt_and_sub_le hW hxa hxy hT ⟨hT,le_rfl⟩).1
  | left =>
    have hx' : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hy' : y<0 := by simpa [Side.ray,Side.sign] using hy
    rw [abs_of_neg hx',abs_of_neg hy'] at hxy
    have hxneg : (fun r => -W r) 0 < -x := by change -W 0 < _; rw [h0]; linarith
    have hxa := (exists_isForwardSol_iff_alive hW.neg hxneg).1
      ((Certify2426.exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
    rw [re_fwdMap_eq_neg_cflow hW (by rwa [h0] : x<W 0) hT ⟨u,hu⟩,
      re_fwdMap_eq_neg_cflow hW (by rwa [h0] : y<W 0) hT ⟨v,hv⟩]
    simp only [Side.sign,neg_mul,one_mul,neg_neg]
    change cflow (-W) (-x) T<cflow (-W) (-y) T
    exact (cflow_lt_and_sub_le hW.neg hxa hxy hT ⟨hT,le_rfl⟩).1

end IGBlueprint.Lib.N42_1PhysicalMarks

#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.word_mark_physical
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.connector_mark_physical
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.alive_beyond_records
#print axioms IGBlueprint.Lib.N42_1PhysicalMarks.forward_real_order
