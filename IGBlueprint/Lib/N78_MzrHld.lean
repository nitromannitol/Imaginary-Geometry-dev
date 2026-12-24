import IGBlueprint.Lib.N78_MzrPln
import IGBlueprint.Lib.N78_MzrSid
import IGBlueprint.Lib.N78_MzcHld

/-!
# Node 78.1, `JoinBackStep`, 8: the held seed line and the sides

`tail_sub`: after the contact the second boundary line is in `L` or in the first one. `held_free`: the held seed line `Lh` is off `L` and off the first boundary line, and it is in the edge of the
observation. **`sides_back`**: the seeds are on their sides of the second boundary line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Myu (Ln joined_rest)
open IGBlueprint.Lib.N78_Muf (Moves)

attribute [-instance] IGBlueprint.curveTopology

theorem tail_sub {X₁ X₂ L C : Curve} {t₂ s₂ : ℝ} (hX₁ : X₁.Simple) (e₁ : X₁.run 1 = pole) (hX₂ : X₂.Simple) (hJ : N78_Myu.Joined X₁ L)
    (hC₁ : AgreeToBank (afterEnd X₁ L) C L) (hC₂ : Merged X₂ L → AgreeToBank (afterEnd X₂ L) C L) (hc : Comes X₂ L t₂ s₂) (hR : RunsOn X₂ L s₂) :
    ∀ r ∈ Icc t₂ 1, X₂.run r ∈ L.trace ∪ X₁.trace := by
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hc
  have hC₂ := hC₂ (runs_merged hX₂ ⟨c3.le, c4⟩ hR)
  obtain ⟨t, t', h0, h2, h3, h4⟩ := hR
  obtain ⟨a, a', g0, g1, g2, g3⟩ := hJ
  have eC := joined_rest hX₁ e₁ g0 g1 g2 g3 hC₁
  have fr := rest_free hX₁ e₁ g0 g1 g2 g3
  obtain ⟨b1, b2⟩ := runs_ends h4
  have et : t = t₂ := hX₂ ⟨h0.le, h2.le.trans h3⟩ ⟨c1.le, c2.le⟩ (b1.symm.trans c5.symm)
  have m' : t' ∈ unitInterval := ⟨(h0.trans h2).le, h3⟩
  have eA : afterEnd X₂ L = X₂.part t' 1 := by
    unfold afterEnd Curve.finish
    rw [b2, N29_5Fin.firstTime_run hX₂ m']
  rw [← eC] at fr
  have eC2 : C = X₂.part t' 1 := (hC₂.eq_of_free' fr).trans eA
  intro r hr
  rcases le_or_gt r t' with h6 | h6
  · have h7 : X₂.run r ∈ L.run '' Icc s₂ 1 := by
      rw [runs_trace ⟨c3.le, c4.le⟩ h0.le h2.le h3 h4]; exact ⟨r, ⟨et ▸ hr.1, h6⟩, rfl⟩
    exact Or.inl (image_mono (Icc_subset_Icc c3.le le_rfl) h7)
  · have h7 : X₂.run r ∈ (X₁.part a' 1).trace := by
      rw [← eC, eC2, N47_3Fin.trace_part X₂ m'.1 m'.2 le_rfl]; exact ⟨r, ⟨h6.le, hr.2⟩, rfl⟩
    rw [N47_3Fin.trace_part X₁ (g0.trans g1).le g2 le_rfl] at h7
    exact Or.inr (image_mono (Icc_subset_Icc (g0.trans g1).le le_rfl) h7)

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}

theorem point_lift {A : Curve} {z : ℂ} (hH : Holds A z) : pointAtSeed A z ∈ H ∧ (lensAtSeed A z).liftMap (pointAtSeed A z) = liftSeed (heldLift A) z :=
  Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensAtSeed A z).liftMap u = liftSeed (heldLift A) z) (N78_Myx.lens_spec hH).1.2.2.2

/-- **The held seed line.** -/
theorem held_free (W : Witness p e δ u D j G x h x' γ) (hM : Moves (pr x j) (pr x' (!j))) (hs : SameLens e j (pr x j)) (hju : E3.aux e x' γ j ≠ N78_Mze.junk) {L Lh : Curve}
    (hL : seedCurve p.q (movingWord p j) (zM e j x) 0 h = L) (F₁ : Fld (zM e j x) L (lineAt p j h)) (hJ : N78_Myu.Joined (lineAt p j h) L)
    (eLh : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h = Lh) (hLh : Ln (zH e j x) Lh) :
    ∀ v ∈ Icc (0:ℝ) 1, Lh.run v ∉ (lineAt p j h).trace ∧ Lh.run v ∉ L.trace ∧ Lh.run v ∈ edgeOf (lensM e j x) (obs e δ x' γ) := by
  set l := lensM e j x with hl
  set X₁ := lineAt p j h with hX₁
  obtain ⟨-, w2, w3, -, w5, w6, w7⟩ := id W
  have hB : Base e x' γ := w2.1
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x' j, pr x' (!j)) := by rw [w3]; exact hM.lifts
  have gl := (N78_Myx.lens_spec hs.1).1
  obtain ⟨glh, gs⟩ := N78_Myx.lens_spec hs.2.1
  have hlk : look (lensAtSeed (pr x j) (e.seed j)) = look l := N78_Myw.look_congr (N78_Mlp.chart_same ho glh.1 gl.1 glh.2.1 gl.2.1 hs.2.2.symm)
  have w7' : E3.aux e x' γ j = (Lh.through X₁.trace).map (atInfinity (lensAtSeed (pr x j) (e.seed j)).project) := by rw [← eLh]; exact w7
  have hm := N78_Mzc.held_map hB ho gl.1 glh.1 hlk hju hLh w7'
  have hfin := (N78_Mzc.hld_of hB ho gl.1 δ glh.1 hlk hju hLh w7').2
  have hc : ContinuousOn (look l) (closure half) := look_cont hM.lifts.1.1 gl.1
  have hon : ∀ v ∈ Icc (0:ℝ) 1, look l (Lh.run v) ∈ (E3.aux e x' γ j).trace := fun v hv => by
    rw [hm, N61_3Fin.map_trace (hc.mono hLh.shut)]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have h7 := hB.2.2.2.2.2.2.1 j
  have hoff : ∀ v ∈ Icc (0:ℝ) 1, look l (Lh.run v) ∉ (pr x' (!j)).trace := fun v hv => by
    by_cases h2 : look l (Lh.run v) = (E3.aux e x' γ j).finish
    · rw [h2]; exact N78_Mzc.fin_off hB δ
    · intro h3
      refine disjoint_left.1 h7.2.2.2.2.2.2.2.2.1 ⟨hon v hv, h2⟩ ?_
      rw [N78_Mwd.pr_union x' j]; exact Or.inr h3
  have hX : ∀ v ∈ Icc (0:ℝ) 1, Lh.run v ∉ X₁.trace := fun v hv hcon => by
    obtain ⟨r, s, hr, hrs, hs1, hch, -⟩ := N78_Mzl.path_aft hM gl.1 gl.2.1
    rw [show l.traversal (relativeLift (heldLift (pr x j)) (pr x' (!j))).packedLine = X₁ from w5] at hch
    refine hoff v hv ?_
    have h1 : look l (Lh.run v) ∈ (X₁.map (look l)).trace := by rw [N61_3Fin.map_trace (hc.mono F₁.sees.2.2.1)]; exact ⟨_, hcon, rfl⟩
    rw [hch, N47_3Fin.trace_part _ hr hrs.le hs1] at h1
    exact image_mono (Icc_subset_Icc hr hs1) h1
  refine fun v hv => ⟨hX v hv, ?_, hLh.shut ⟨v, hv, rfl⟩, Or.inr ?_⟩
  · rintro ⟨w, hw, ew⟩
    have hT0 := N78_Myu.first_mem L X₁.trace
    obtain ⟨t, t', a0, a1, a2, a3⟩ := hJ
    rcases lt_or_ge w (L.firstTime X₁.trace) with h1 | h1
    · have hT1 : L.firstTime X₁.trace < 1 := N78_Myu.joined_time F₁.sees.1 a0 a1 a2 a3
      have w6' : E3.aux e x' γ (!j) = (L.through X₁.trace).map (atInfinity l.project) := by rw [← hL]; exact w6
      have ha' : E3.aux e x' γ (!j) = (L.part 0 (L.firstTime X₁.trace)).map (look l) := by
        rw [w6']; exact (F₁.ln.head gl.1.1 hc hT0.1 hT1).1
      have hsub : (L.part 0 (L.firstTime X₁.trace)).trace ⊆ closure half := (N78_Myu.part_sub (subset_refl _) le_rfl hT0.1 hT0.2).trans F₁.ln.shut
      have h2 : look l (Lh.run v) ∈ (E3.aux e x' γ (!j)).trace := by
        rw [ha', N61_3Fin.map_trace (hc.mono hsub), N47_3Fin.trace_part _ le_rfl hT0.1 hT0.2, ← ew]
        exact ⟨_, ⟨w, ⟨hw.1, h1.le⟩, rfl⟩, rfl⟩
      have hd := hB.2.2.2.2.1
      cases j
      · exact disjoint_left.1 hd (hon v hv) h2
      · exact disjoint_left.1 hd h2 (hon v hv)
    · refine hX v hv ?_
      have h2 : L.run w ∈ X₁.run '' Icc t t' := by rw [← runs_trace hT0 a0.le a1.le a2 a3]; exact ⟨w, ⟨h1, hw.2⟩, rfl⟩
      rw [← ew]; exact image_mono (Icc_subset_Icc a0.le a2) h2
  · refine N78_Mza.lines_of (δ := δ) j ?_
    rw [(N78_Mxi.arr hB j).2.2]; exact Or.inl (hon v hv)

/-- **The sides come back.** -/
theorem sides_back (W : Witness p e δ u D j G x h x' γ) (hM : Moves (pr x j) (pr x' (!j))) (hs : SameLens e j (pr x j)) (hju : E3.aux e x' γ j ≠ N78_Mze.junk) {L Lh X₂ : Curve}
    (hL : seedCurve p.q (movingWord p j) (zM e j x) 0 h = L) (F₁ : Fld (zM e j x) L (lineAt p j h)) (hJ : N78_Myu.Joined (lineAt p j h) L)
    (eLh : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h = Lh) (hLh : Ln (zH e j x) Lh) {y : ℝ} (hy : y ≠ 0) (hy1 : Lh.run 1 = realPt y)
    (g₁ : N5_3Fin.Good (lineAt p j h)) (g₂ : N5_3Fin.Good X₂) {t₂ : ℝ} (hb : ∀ r ∈ Ico (0:ℝ) t₂, X₂.run r ∉ edgeOf (lensM e j x) (obs e δ x' γ))
    (ha : ∀ r ∈ Icc t₂ 1, X₂.run r ∈ L.trace ∪ (lineAt p j h).trace) (hzM : onRight X₂ (zM e j x) ↔ onRight (lineAt p j h) (zM e j x)) :
    (onRight X₂ (zM e j x) ↔ (e.side (!j) != j) = true) ∧ (onRight X₂ (zH e j x) ↔ (e.side (!j) != j) = false) := by
  obtain ⟨-, w2, w3, -, w5, -⟩ := id W
  have hB : Base e x' γ := w2.1
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x' j, pr x' (!j)) := by rw [w3]; exact hM.lifts
  obtain ⟨gl, gm⟩ := N78_Myx.lens_spec hs.1
  obtain ⟨glh, gs⟩ := N78_Myx.lens_spec hs.2.1
  have hzm := point_lift hs.1
  have hzh := point_lift hs.2.1
  have hch := N78_Mlp.chart_same ho glh.1 gl.1 glh.2.1 gl.2.1 hs.2.2.symm
  have hz : (lensM e j x).liftMap (zH e j x) = liftSeed (heldLift (pr x j)) (e.seed j) := by
    rw [← hzh.2]
    show unpack ((lensM e j x).chart (pt (zH e j x))) = unpack ((lensAtSeed (pr x j) (e.seed j)).chart (pt (zH e j x)))
    rw [hch (subset_closure ⟨_, hzh.1, rfl⟩)]
  have s1 := wit_side hB ho gl.1 hzm.1 (!j) (by rw [show (lensM e j x).liftMap _ = _ from hzm.2]; exact gm) w5
  have s2 := wit_side hB ho gl.1 hzh.1 j (by rw [show (lensM e j x).liftMap _ = _ from hz]; exact gs) w5
  have fr := held_free W hM hs hju hL F₁ hJ eLh hLh
  have r1 := wall_side g₁ hzh.1 hLh.start (fun v hv => hLh.half hv.1 hv.2) hy hy1 fun v hv => (fr v hv).1
  have r2 := wall_side g₂ hzh.1 hLh.start (fun v hv => hLh.half hv.1 hv.2) hy hy1 fun v hv => by
    rintro ⟨r, hr, er⟩
    rcases lt_or_ge r t₂ with h1 | h1
    · exact hb r ⟨hr.1, h1⟩ (er ▸ (fr v hv).2.2)
    · rcases ha r ⟨h1, hr.2⟩ with h2 | h2
      · exact (fr v hv).2.1 (er ▸ h2)
      · exact (fr v hv).1 (er ▸ h2)
  refine ⟨hzM.trans s1, (r2.trans r1.symm).trans (s2.trans ?_)⟩
  have hne := hB.2.2.2.1
  have key : ∀ f : Bool → Bool, f false ≠ f true → ∀ i : Bool, ((f i != i) = true ↔ (f (!i) != i) = false) := by decide
  exact key e.side hne j

end IGBlueprint.Lib.N78_Mzr
