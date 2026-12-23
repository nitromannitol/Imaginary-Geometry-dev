import IGBlueprint.Lib.N50_2FinDep
import IGBlueprint.Lib.N50_2FinLdf

/-!
# Node 50.2: the walls of the late band

`wallTo_eq`: the wall up to the entry of the lower disk, by its parameter. `lft_of`: the map of the late band lifts the walls to the cover.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk lineArc)

local notation "I" => unitInterval

variable {d : Host} {Λ : ℂ → ℂ} {C : Chamber} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S' : ℝ → ℂ} {Z : Side → Set ℝ}
  {u w : Side → Lens → ℝ} {P : Side → ℝ → ℝ}

theorem wallTo_eq (H : Wls (wA d) (wP d) T B φ S' Z u w P) (hV : d.V ∈ T) (s : Side) :
    wallTo d s = (fun y => pt (lineArc (wl (wA d) (wP d) s).pos y)) '' Icc 0 (u s d.V) := by
  have hu := H.uI hV s
  have he := (H.wal s).en d.V hV
  ext p
  constructor
  · rintro ⟨y, y₁, h0, h1, h2, rfl, h3⟩
    have h4 : y₁ = u s d.V := H.linj s ⟨h0.trans h1, h2⟩ hu (h3.trans he)
    exact ⟨y, ⟨h0, h4 ▸ h1⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, u s d.V, hy.1, hy.2, hu.2, rfl, he.symm⟩

theorem wallTo_sub (H : Wls (wA d) (wP d) T B φ S' Z u w P) (hV : d.V ∈ T) (s : Side) : wallTo d s ⊆ H.lateK d.V := by
  rw [wallTo_eq H hV]; rintro _ ⟨y, hy, rfl⟩; exact H.late_wall hy

theorem cover_target (S : Site d) : d.inC (coverIn d.q (pt 0)) = pt d.u := by
  have h1 : coverIn d.q (pt 0) = pt d.q := by
    show diskToHalf d.q (coverDisk d.q (pt 0)) = _
    rw [N57_2Fin.cov_zero]; simp [diskToHalf, pt]
  rw [h1, S.q_eq]

/-- **The lift of the walls.** -/
theorem lft_of (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) (j : ℤ) (H : Wls (wA d) (wP d) T B φ S' Z u w P) (M : Pct (lamMap h j) H d.V)
    (hO : OverD (Mh d) (H.lateK d.V)) (hs : lamMap h j '' H.lateK d.V ⊆ closure half) (he : lamMap h j d.V.entry = C.leave) :
    Lft d C (lamMap h j) := by
  have hsub := fun s => wallTo_sub H M.mem s
  refine ⟨fun s => ?_, fun s => M.cont.mono (hsub s), fun s p hp => hs ⟨p, hsub s hp, rfl⟩, fun s p hp => ?_, he⟩
  · rw [wallTo_eq H M.mem]; exact ⟨_, ⟨(H.uI M.mem s).1, le_rfl⟩, ((H.wal s).en d.V M.mem).symm⟩
  · rcases hO p (hsub s hp) with rfl | ⟨w, rfl, hw⟩
    · show d.inC (coverIn d.q (lamMap h j (pt (-1)))) = _
      rw [lamMap_end, cover_target S, show expPacked (pt (-1)) = pt 0 from ite_eq_left rfl]
      show _ = pt (0 + d.u); rw [zero_add]
    · show d.inC (coverIn d.q (lamMap h j (pt (pk w)))) = _
      rw [(lam_cover hc S h j hw).1, N34_5FinPrj.expPacked_pk]; rfl

end IGBlueprint.Lib.N50_2Fin
