import IGBlueprint.Lib.N32_1FinDen
import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N15_3Access

/-!
# Node 32.3, step `SideStep`: the two regions about a seed

* `off_ray`: the points of a strip are off the ray.
* `disj_sides`: `Lf` and `Rt` are disjoint. `cover_sides`: together they are the complement of the two rays.
* `split_left`, `split_sphere`: topology of two disjoint open sets with the common boundary `K`, in the plane and on the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

section Regions

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v w a : ℂ} {d c : ℤ}

/-- The points of a strip are off the ray. -/
theorem off_ray {E : PlaneRay} (H : Hub E v) (ha : a ∈ Gap E c) (r : ℝ) : pos E v r ≠ Complex.exp a + v := by
  intro h
  rw [← exp_line H.nice 0 r] at h
  obtain ⟨n, hn⟩ := exists_turn (add_right_cancel h).symm
  have h0 : a ∈ range (line E n) := ⟨r, by rw [hn, ← line_turn, zero_add]⟩
  have h1 := (properLine H.nice n).subset_closure_sides h0
  rcases le_or_gt n c with h2 | h2
  · exact not_up_down H.nice ha.1 (closure_mono (H.down_le h2) h1.2)
  · exact not_down_up H.nice ha.2 (closure_mono (H.up_le (show c + 1 ≤ n by omega)) h1.1)

/-- The logarithm of a point of the left region is in a strip of both rays. -/
theorem gap_lf (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
    (ha : a ∈ upSet (line (e v) 0) ∩ downSet (line (e' v) (0 + 1 - d))) : a ∈ Gap (e v) 0 ∧ a ∈ Gap (e' v) (-d) := by
  have h1 := (hd (-d)).1
  rw [show -d + d = 0 by ring] at h1
  refine ⟨⟨ha.1, (sand hd 0).2 ha.2⟩, up_sub (properLine (W.nR v hv) _) (properLine (W.nL v hv) _) h1 ha.1, ?_⟩
  rw [show -d + 1 = 0 + 1 - d by ring]; exact ha.2

/-- The logarithm of a point of the right region is in a strip of both rays. -/
theorem gap_rt (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)
    (ha : a ∈ upSet (line (e' v) (0 + 1 - d)) ∩ downSet (line (e v) (0 + 1))) :
    a ∈ Gap (e v) 0 ∧ a ∈ Gap (e' v) (0 + 1 - d) := by
  have h1 := (hd (0 + 1 - d)).2
  rw [show (0 : ℤ) + 1 - d + d = 0 + 1 by ring] at h1
  exact ⟨⟨up_sub (properLine (W.nL v hv) _) (properLine (W.nR v hv) _) (sand hd 0).1 ha.1, ha.2⟩, ha.1, h1 ha.2⟩

/-- **The two regions are disjoint.** -/
theorem disj_sides (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) : Disjoint (Lf e e' d v) (Rt e e' d v) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
  obtain ⟨n, hn⟩ := exists_turn (add_right_cancel h)
  have h1 := (gap_lf W hv hd ha).1
  have h2 := (gap_rt W hv hd hb).1
  have h3 := gapOnce _ _ (W.hub hv) 0 a n h1 (hn ▸ ⟨subset_closure h2.1, subset_closure h2.2⟩)
  rw [h3, turn_zero, add_zero] at hn
  subst hn
  exact disjoint_left.1 (properLine (W.nR v hv) (0 + 1 - d)).sides.2.2.1 hb.1 ha.2

/-- A point off the ray and different from the seed has a logarithm in the strip `0`. -/
theorem exists_gap (H : Hub (e v) v) (hw : w ≠ v) (h : ∀ r, pth e v r ≠ w) : ∃ a ∈ Gap (e v) 0, Complex.exp a + v = w := by
  have he := H.nice
  have h0 : ∀ a, Complex.exp a + v = w → ∀ i, a ∉ range (line (e v) i) := by
    rintro a ha i ⟨r, rfl⟩
    exact h r ((exp_line he i r).symm.trans ha)
  have hl : Complex.exp (Complex.log (w - v)) + v = w := by rw [Complex.exp_log (sub_ne_zero.2 hw), sub_add_cancel]
  obtain ⟨c, hc⟩ := N29_1.exists_between (F := line (e v)) (fun i => properLine he i)
    (c := fullTurn) (by unfold fullTurn; positivity) (fun i t => by unfold line deck; push_cast; ring)
    (B := {Complex.log (w - v)}) (singleton_nonempty _) fun i => by
      have h1 : Complex.log (w - v) ∈ upSet (line (e v) i) ∪ downSet (line (e v) i) := by
        rw [(properLine he i).sides.2.2.2.1]; exact h0 _ hl i
      exact h1.imp (fun h => singleton_subset_iff.2 (subset_closure h)) fun h => singleton_subset_iff.2 (subset_closure h)
  have h2 : Complex.log (w - v) + turn (-c) ∈ Strip (e v) (c + -c) := strip_shift he (singleton_subset_iff.1 hc)
  rw [add_neg_cancel] at h2
  have h3 : Complex.exp (Complex.log (w - v) + turn (-c)) + v = w := by rw [exp_turn]; exact hl
  exact ⟨_, gap_of_strip he h2 (h0 _ h3 _) (h0 _ h3 _), h3⟩

/-- **The two regions fill the complement of the rays.** -/
theorem cover_sides (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    Lf e e' d v ∪ Rt e e' d v = (tr (pth e v) v ∪ tr (pth e' v) v)ᶜ := by
  have off : ∀ {a : ℂ} {c c' : ℤ}, a ∈ Gap (e v) c → a ∈ Gap (e' v) c' →
      Complex.exp a + v ∈ (tr (pth e v) v ∪ tr (pth e' v) v)ᶜ := fun {a c c'} h1 h2 h => by
    have hne : Complex.exp a + v ≠ v := fun h => Complex.exp_ne_zero a (by simp at h)
    rcases h with (h | ⟨r, h⟩) | (h | ⟨r, h⟩)
    · exact hne h
    · exact off_ray (W.hub hv) h1 r h
    · exact hne h
    · exact off_ray (W.sw.hub hv) h2 r h
  refine Subset.antisymm (union_subset ?_ ?_) fun w hw => ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact off (gap_lf W hv hd ha).1 (gap_lf W hv hd ha).2
  · rintro _ ⟨a, ha, rfl⟩
    exact off (gap_rt W hv hd ha).1 (gap_rt W hv hd ha).2
  · obtain ⟨a, ha, rfl⟩ := exists_gap (W.hub hv) (fun h => hw (Or.inl (h ▸ mem_insert _ _)))
      fun r h => hw (Or.inl (mem_insert_of_mem _ ⟨r, h⟩))
    have h1 : a ∈ upSet (line (e' v) (0 + 1 - d)) ∪ downSet (line (e' v) (0 + 1 - d)) := by
      rw [(properLine (W.nR v hv) _).sides.2.2.2.1]
      rintro ⟨r, hr⟩
      refine hw (Or.inr (mem_insert_of_mem _ ⟨r, ?_⟩))
      rw [← hr]; exact (exp_line (W.nR v hv) _ r).symm
    exact h1.symm.imp (fun h => ⟨a, ⟨ha.1, h⟩, rfl⟩) fun h => ⟨a, ⟨h, ha.2⟩, rfl⟩

end Regions

section Top

variable {U V K : Set ℂ}

/-- The closure of one side is the complement of the other one, and the side is regular open. -/
theorem split_left (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hc : U ∪ V = Kᶜ) (h1 : K ⊆ closure U)
    (h2 : K ⊆ closure V) : closure U = Vᶜ ∧ interior Vᶜ = U := by
  have key : ∀ {A B : Set ℂ}, IsOpen B → Disjoint A B → A ∪ B = Kᶜ → K ⊆ closure A → closure A = Bᶜ :=
    fun {A B} hB hAB hc h => by
      refine Subset.antisymm (subset_compl_iff_disjoint_right.2 (hAB.closure_left hB)) fun x hx => ?_
      by_cases hK : x ∈ K
      · exact h hK
      · exact subset_closure ((hc.ge hK).resolve_right hx)
  refine ⟨key hV hUV hc h1, ?_⟩
  rw [interior_compl, key hU hUV.symm ((union_comm V U).trans hc) h2, compl_compl]

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

/-- The image of the complement on the sphere, with the point at infinity. -/
theorem compl_pt (A : Set ℂ) : (pt '' A)ᶜ = insert pole (pt '' Aᶜ) := by
  ext p
  rcases p with _ | q
  · exact iff_of_true (fun ⟨q, _, hq⟩ => OnePoint.coe_ne_infty q hq) (mem_insert _ _)
  · change pt q ∈ _ ↔ pt q ∈ _
    rw [mem_compl_iff, pt_inj.mem_set_image, mem_insert_iff, pt_inj.mem_set_image, mem_compl_iff]
    exact ⟨Or.inr, fun h => h.resolve_left (OnePoint.coe_ne_infty q)⟩

theorem open_pt {A : Set ℂ} (hA : IsOpen A) : IsOpen (pt '' A) := OnePoint.isOpenEmbedding_coe.isOpenMap A hA

/-- The closure of an unbounded set on the sphere. -/
theorem closure_pt {A : Set ℂ} (h : ∀ R : ℝ, ∃ z ∈ A, R < ‖z‖) : closure (pt '' A) = insert pole (pt '' closure A) := by
  refine Subset.antisymm (closure_minimal ((image_mono subset_closure).trans (subset_insert _ _)) ?_)
    (insert_subset (IGBlueprint.Lib.N15_3Acc.pole_mem_closure h) (image_closure_subset_closure_image OnePoint.continuous_coe))
  have h1 := (open_pt (isClosed_closure (s := A)).isOpen_compl).isClosed_compl
  rwa [compl_pt, compl_compl] at h1

/-- **The common boundary on the sphere.** -/
theorem split_sphere (hV : IsOpen V) (hc : U ∪ V = Kᶜ) (hcl : closure V = Uᶜ) (h : ∀ R : ℝ, ∃ z ∈ V, R < ‖z‖) :
    frontier (insert pole (pt '' Vᶜ)) = insert pole (pt '' K) := by
  rw [← compl_pt, frontier_compl, frontier, closure_pt h, (open_pt hV).interior_eq, hcl, ← compl_pt, sdiff_eq,
    ← compl_union, ← image_union, hc, compl_pt, compl_compl]

end Top

end IGBlueprint.Lib.N32_3Fin
