import IGBlueprint.Lib.N11_4RdpTop
import IGBlueprint.Lib.N11_4RdlStep

/-!
# Node 11.4, `DepPartS`: the bottom box is met for all walks in `liveS`

`box_of_middle₀`: `N11_4Rdl.box_of_middle` with the two ends exchanged. `meets_liveS`, `depPartS_of_steps`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.R11w IGBlueprint.R11w.Rdm IGBlueprint.R11w.Crl IGBlueprint.R11w.Jn IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec
open IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

variable {A : Scheme} {p : Profile} {L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

/-- **The box step at the bottom**, for two walks with one record. -/
theorem box_of_middle₀ (hA : ∀ e, (A e).valid p e L) (hB : Based p L A J₀ J₁) {C : Copy A} (T : Tied p L J₀ J₁ C D D₀ D₁)
    {w w' : Walks} (hw : w ∈ C.wTest p L D) (hw' : w' ∈ C.wTest p L D)
    (hr : (recEnds C p L D w').1 = (recEnds C p L D w).1) {x : Curve} (hx : x ∈ C.mTest L D true false)
    (hxo : x.openTrace ⊆ reg (shields w')) :
    ∃ q ∈ reg (shields w), zm .bottom (h₀ J₀ D₀) q ∈ (box₀ J₀).box.area := by
  have ok := hB.ends.ok₀
  have eL : J₀.L = L := hB.len
  have ep : J₀.p = p := hB.prof
  have hL : 0 < L := eL ▸ ok.pos
  have hD : 40 * L < D := by linarith [T.clear.1]
  have eh : h₀ J₀ D₀ = D₀ + J₀.a * L := by rw [← eL]; rfl
  have hv : (J₀.A.mid J₀.i).B.valid := (ok.valid.1 J₀.i).1
  have hf := hx.2 .bottom
  rw [T.lab₀, T.hgt₀, eh] at hf
  have hU : Uses (J₀.A.mid J₀.i) .bottom (zoomEnd .bottom (D₀ + J₀.a * L) x) := ⟨half_zoom hx.1.1 _ _, simple_zoom _ _ hx.1.2.1, hf⟩
  obtain ⟨hconn, ⟨q, hq, hqo, hqv⟩, ⟨q', hq', hqe⟩, -⟩ := rest_facts hv hx.1 hf.1
  have off : ∀ w ∈ C.wTest p L D, Disjoint (rest (J₀.A.mid J₀.i).B .bottom (D₀ + J₀.a * L) x) (tips C p L D w .bottom) := fun w hw => by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    exact mid_off ok C hB.lab₀ ep hB.bot eL T.edge₀ T.deep₀ hA hD hw hx.1 hU s hz hs
  -- the point on the box is low
  have qlow : low 0 (End.bottom.turn q) := by
    have hg : q ∈ (J₀.A.mid J₀.i).gate .bottom (D₀ + J₀.a * L) := ⟨_, hqv, dil_cancel _ q⟩
    have h1 := gate_low hv (hB.bot ▸ eL ▸ (ok.valid.1 J₀.i)).2.1 hL .bottom hg
    have h2 : L < D₀ + J₀.a * L := by nlinarith [T.low₀, (Nat.cast_nonneg J₀.a : (0:ℝ) ≤ J₀.a)]
    exact low_mono (by linarith) h1
  have hS := hw.1.1
  have hS' := hw'.1.1
  have hqS' : q ∈ reg (shields w') := hxo hqo
  -- it is not on the shields of `w`
  have hqS : q ∉ pair (shields w) := by
    intro h
    obtain ⟨s, hs⟩ := mem_pair.1 h
    rcases (split_mem (split_walk hL hA C hD hw s)).1 hs with ⟨e, k⟩ | k
    · cases e
      · exact disjoint_left.1 (off w hw) hq (mem_iUnion.2 ⟨s, k⟩)
      · exact not_both (by decide : End.bottom ≠ .top) qlow (tips_low hL hA C hD hw (mem_iUnion.2 ⟨s, k⟩))
    · rw [← same_between hr s] at k
      exact disjoint_left.1 (reg_off hS') hqS' (mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw' s)).2 (Or.inr k)⟩)
  have sub : ∀ e, tips C p L D w e ⊆ pair (shields w) := fun e z h => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    exact mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw s)).2 (Or.inl ⟨e, hs⟩)⟩
  have hT : pair (shields w) ∩ (tips C p L D w .top ∪ tips C p L D w' .top) = tips C p L D w .top := by
    ext z
    constructor
    · rintro ⟨h, k | k⟩
      exacts [k, pair_tips hL hA C hD hw hw' hr h k]
    · exact fun h => ⟨sub _ h, Or.inl h⟩
  have hBt : (pair (shields w) ∪ (tips C p L D w .top ∪ tips C p L D w' .top)) ∩ (tips C p L D w .bottom ∪ tips C p L D w' .bottom) =
      tips C p L D w .bottom := by
    have lo : ∀ {e z}, z ∈ tips C p L D w e ∪ tips C p L D w' e → low 0 (e.turn z) := fun h =>
      h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
    ext z
    constructor
    · rintro ⟨h | h, k⟩
      · exact k.elim id fun k => pair_tips hL hA C hD hw hw' hr h k
      · exact (not_both (by decide : End.top ≠ .bottom) (lo h) (lo k)).elim
    · exact fun h => ⟨Or.inl (sub _ h), Or.inl h⟩
  refine ⟨q, region_transfer hS hS' ((closed_tips C w .top).union (closed_tips C w' .top))
    ((closed_tips C w .bottom).union (closed_tips C w' .bottom)) (hT ▸ tips_conn hL hA C hD hw .top)
    (hBt ▸ tips_conn hL hA C hD hw .bottom) ?_ l_off (P := Far .top) (Q := rest (J₀.A.mid J₀.i).B .bottom (D₀ + J₀.a * L) x ∪ Far .bottom)
    (far_conn _) ?_ ?_ ?_ ?_ (l_far _) (Or.inl hq) (Or.inr (l_far _)) hqS' hqS, ?_⟩
  · intro z hz
    obtain ⟨s, hs⟩ := mem_pair.1 hz
    rcases (split_mem (split_walk hL hA C hD hw' s)).1 hs with ⟨e, k⟩ | k
    · cases e
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨s, k⟩))
      · exact Or.inl (Or.inr (Or.inr (mem_iUnion.2 ⟨s, k⟩)))
    · rw [same_between hr s] at k
      exact Or.inl (Or.inl (mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw s)).2 (Or.inr k)⟩))
  · refine hconn.union q' hq' ?_ (far_conn _)
    show ¬ low 0 (End.bottom.turn q')
    rw [hqe]; exact not_low_pole
  · refine disjoint_left.2 fun z hz h => hz ?_
    exact h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
  · refine Disjoint.union_left (Disjoint.union_right (off w hw) (off w' hw')) (disjoint_left.2 fun z hz h => hz ?_)
    exact h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
  · exact fun h => not_both (by decide : End.bottom ≠ .top) qlow h
  · have e3 : (box₀ J₀).box = (J₀.A.mid J₀.i).B := (ok.models.midBox J₀.i).box
    rw [e3, eh]
    exact image_mono (sep_subset _ _) hqv

/-- **The region between the shields meets the bottom box**, for all walks in `liveS`. -/
theorem meets_liveS {k : ℝ} (hk : ordinary k) (h1 : p.one = none) (hA : ∀ e, (A e).valid p e L) (hB : Based p L A J₀ J₁) {C : Copy A}
    (T : Tied p L J₀ J₁ C D D₀ D₁) {w : Walks} (hw : w ∈ liveS C p k L D) : Meets k p J₀ D₀ w := by
  obtain ⟨h, w', hw', hr⟩ := hw
  obtain ⟨x, hx, hxo⟩ : ∃ x ∈ C.mTest L D true false, x.openTrace ⊆ (redrawData k p (shields w')).region := by
    by_contra hn
    push Not at hn
    exact hw'.2 (measure_mono_null hn (ae_iff.1 (open_trace hk h1 hw'.1.1.1)))
  obtain ⟨q, ⟨z, hz, rfl⟩, ha⟩ := box_of_middle₀ hA hB T h hw'.1 hr hx hxo
  exact ⟨_, ⟨z, hz, by show dilation _ _ = _; rw [hB.bot]; rfl⟩, ha⟩

/-- **`DepPartS` from the two open steps.** -/
theorem depPartS_of_steps (hRear : RearStep) (hAg : AgreeStep) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) :
    DepPartS N11_4Gek.AdmUsedK k p := by
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := dep_on hRear hAg hk hp hL hA hB
  have val : ∀ e, (A e).valid p e L := fun e => hA.1.1.1.1 e
  exact ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => H C D D₀ D₁ hD ht _ (fun w hw => hw.1) fun w hw => meets_liveS hk h1 val hB ht hw,
    fun ε hε => (N ε hε).mono fun R hR C D D₀ D₁ hD ht _ => hR C D D₀ D₁ hD ht _ (fun w hw => hw.1) fun w hw =>
      meets_liveS hk h1 val hB ht hw⟩

end IGBlueprint.Lib.N11_4Rdp
