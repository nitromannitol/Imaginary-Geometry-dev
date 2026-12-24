import IGBlueprint.Lib.N11_4AvtJoin

/-!
# Node 11.4, the arrival: the topology of the cut (`TopStep`)
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint
namespace Lib.N11_4Avt

open IGBlueprint.Lib.N11_4Arv

/-- **A2.** -/
theorem topStep : TopStep := fun J hJ hu k hk =>
  { open_conn := by
      obtain ⟨C, -, h1, h2, h3, h4⟩ := acut_join hJ hu hk
      -- a point of the joining set other than its two ends
      have h5 : ((acut J k)ᶜ).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have h6 : C ⊆ {k.2.start, J.e.turn (pt 0)} := fun p hp => by
          by_contra hn
          have := h4 ⟨hp, hn⟩
          rw [h] at this
          exact this
        have h7 : C.Subsingleton := by
          by_contra hn
          exact h1.isPreconnected.infinite_of_nontrivial (Set.not_subsingleton_iff.1 hn) ((Set.toFinite _).subset h6)
        exact turn_line J.e (h7 h2 h3 ▸ hk.half (start_mem _))
      exact ⟨h5, acut_compl hk⟩
    conn := acut_conn hk
    loc := acut_loc J k
    line := fun _ h1 h2 h3 => acut_line hk h1 h2 h3
    corner := acut_corner hk
    tip := acut_tip hk
    join := acut_join hJ hu hk }

end Lib.N11_4Avt
end IGBlueprint
