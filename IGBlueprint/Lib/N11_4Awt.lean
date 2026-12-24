import IGBlueprint.Lib.N11_4AwtJoin

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the domain of a key (`TopStepB`, the corrected B4)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv IGBlueprint.Lib.N11_4Arw

/-- **B4.** -/
theorem topStepB : TopStepB := by
  intro J hJ hA hU P Z V sP hV hVZ
  obtain ⟨O, hO, hOd, hS⟩ := exists_hull hJ sP hV hVZ
  refine ⟨hullO J O, hS, fun r N₀ B₀ x ok Fl hE hk R => ⟨?_, sidesA hJ ok Fl.facts hE R⟩⟩
  have F := Fl.facts
  obtain ⟨Y, Y1, Y2, Y3, Y4, Y5⟩ := exists_join hJ hA hU sP.area hOd ok F hE hk R
  set k := x.key J .redraw with hkd
  have hm : (J.box .free).F.box.F ⟨-1 / 2, 0⟩ ∈ (J.box .free).F.box.F '' fore :=
    mem_image_of_mem _ ⟨⟨by show (-1 : ℝ) < -1 / 2; norm_num, by show (-1 / 2 : ℝ) < 0; norm_num⟩, by show |(0 : ℝ)| < 2; norm_num⟩
  set U := connectedComponentIn (gcut J k)ᶜ ((J.box .free).F.box.F ⟨-1 / 2, 0⟩) with hUd
  have hYU : Y ⊆ U := Y2.subset_connectedComponentIn (Y3 hm) Y5
  have hUs : U ⊆ half := fun p hp => not_not.1 fun h =>
    connectedComponentIn_subset (gcut J k)ᶜ _ hp (Or.inl (Or.inl (Or.inl h)))
  have htip : k.2.start ∈ closure Y := closure_mono Y3 (tip_fore hJ hk)
  refine ⟨U, {
    comp := ⟨_, Y5 (Y3 hm), rfl⟩
    inner := Y3.trans hYU
    conn := gcut_conn hJ F hk
    loc := gcut_loc hJ F
    punct := fun p hp hw hs => gcut_punct hJ F hk (closure_mono hUs hp) hw hs
    tip := gcut_tip hJ F hk
    join := ⟨insert k.2.start (insert (J.e.turn (pt 0)) Y), ?_, ⟨⟨_, Or.inl rfl⟩, ?_⟩, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩ }⟩
  · exact insert_subset (closure_minimal Y1 hS.closed htip) (insert_subset (closure_minimal Y1 hS.closed Y4) Y1)
  · exact Y2.subset_closure ((subset_insert _ _).trans (subset_insert _ _)) (insert_subset htip (insert_subset Y4 subset_closure))
  · rintro p ⟨h | h | h, hn⟩
    · exact absurd (Or.inl h) hn
    · exact absurd (Or.inr h) hn
    · exact hYU h

end Lib.N11_4Awt
end IGBlueprint
