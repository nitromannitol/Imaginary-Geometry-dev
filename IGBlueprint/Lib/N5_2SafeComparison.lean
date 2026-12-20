import IGBlueprint.Lib.N5_2PocketMatch
import IGBlueprint.Lib.N5_2FieldMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- Every valid physical comparison nest buffered inside the same
genuine pocket has matching boundary readings and identical pulled
observations, for each realization of the holder field. -/
theorem safe_comparison {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hsafe : MapsTo (translate ((v-u:ℝ):ℂ)) (closure (onSphere N.outer.inside)) (onSphere p.dom∪p.base))
    (hw : ((wordSteps k (pocketWord p (b.word k u θ) (-2))).word k x 0).ready) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let f := InverseOn p.chart (closure half)
    let A : Launch := ⟨b.word k v θ,id,fun _=>0⟩
    let B : Launch := ⟨d.word k x 0,embedAt f (v-u) x,fun z=> -p.arg (localCoord f (z+(v-u:ℝ)))⟩
    B.valid N ∧ A.matchesOn N k B ∧ ∀ H₀ : HField,
      B.localField N k (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H₀)) =
      A.localField N k (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H₀) := by
  intro d f A B
  let y := v-u
  have hB : B.valid N := pocket_inverse_launch hp hN hw h0 hsafe
  have hOpen (z : ℂ) (hz : z∈points N.outer.inside) : z+y∈points p.dom := by
    have hn := hsafe (subset_closure (show pt z∈onSphere N.outer.inside from ⟨_,hz,rfl⟩))
    change pt (z+y)∈onSphere p.dom∪p.base at hn
    rcases hn with hn|hn
    · obtain ⟨a,ha,he⟩ := hn
      exact OnePoint.coe_injective he ▸ ha
    · obtain ⟨r,_,he⟩ := hp.2.2.2.2.2.1 hn
      have hh : 0<(z+y).im := add_real_mem (inside_le_hWin hN.2.2.1 hz) y
      rw [←OnePoint.coe_injective he] at hh
      simp at hh
  have hflat (r : ℝ) (hr : r∈N.outer.flat) : realPt (r+v-u)∈p.base := by
    have hn := hsafe (realPt_mem_closure hN.2.2.1 hr)
    have he : translate (y:ℂ) (realPt r)=realPt (r+v-u) := by
      change pt ((r:ℂ)+y)=pt (((r+v-u:ℝ)):ℂ)
      rw [show r+v-u=r+y by dsimp [y]; ring,ofReal_add]
    rw [he] at hn
    rcases hn with hd|hb
    · exact ((N4_5B.realPt_mem_frontier _).2 (N6_6Region.dom_in hp hd).1).elim
    · exact hb
  have hOpen' : ∀ z∈points N.outer.inside,z+(↑v-↑u)∈points p.dom := by
    intro z hz
    simpa only [y,Complex.ofReal_sub] using hOpen z hz
  have hmatch := pocket_launch_matches (θ := θ) (N := N) hk hb hp hx h0 hOpen' hflat
  refine ⟨hB,?_,?_⟩
  · change (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N k
      ⟨d.word k x 0,embedAt f (v-u) x,fun z=> -p.arg (localCoord f (z+(v-u:ℝ)))⟩
    simpa only [Complex.ofReal_sub] using hmatch
  intro H₀
  let W := N.middle.inside
  let g := localCoord B.embed
  obtain ⟨hfd,hfm,hfi,_,_⟩ := N4_5J.pocket_facts hp
  obtain ⟨hgm,hgf,hfg,_,_⟩ := pocket_inverse_facts hp
  have hF : MapsTo f (onSphere p.dom) half := by
    intro z hz
    rw [←N9_8.image_half hp] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [show f (p.chart a)=a from N6_6Branch.inverse_at hp (subset_closure ha)]
    exact ha
  have hsub := middle_subset_outer hN
  have hshift (z : ℂ) (hz : z∈points W) : g z+x=localCoord f (z+y) := by
    change localCoord (embedAt f y x) z+x=localCoord f (z+y)
    rw [localCoord_embedAt_on hF y x (hOpen _ (hsub hz)),sub_add_cancel]
  have hG : MapsTo g (points W) H := by
    intro z hz
    have h := hB.2.2.2.2.1 (show pt z∈onSphere N.outer.inside from ⟨_,hsub hz,rfl⟩)
    obtain ⟨a,ha,he⟩ := h
    change value (B.embed (pt z))∈H
    rw [←he]
    exact ha
  have hBarg : Lift (points W) g B.arg := ⟨hB.2.2.2.2.2.2.2.1.1.mono hsub,
    fun z hz=>hB.2.2.2.2.2.2.2.1.2 z (hsub hz)⟩
  change coordField W g B.arg (chi k) (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H₀)) = _
  exact common_pocket_field (inside_le_hWin hN.2.1) hfd hfi hfm hp.2.2.2.2.2.2.2.2.2.1
    (hB.2.2.2.2.2.2.1.mono hsub) ((injOn_localCoord hB).mono hsub) hG hBarg
    (fun z hz=>by rw [hshift z hz]; exact hfg (hOpen z (hsub hz)))
    (fun z hz=>by rw [hshift z hz]; change p.arg (localCoord f (z+y)) + -p.arg (localCoord f (z+y))=0; exact add_neg_cancel _) H₀

end IGBlueprint.Lib.N5_2
