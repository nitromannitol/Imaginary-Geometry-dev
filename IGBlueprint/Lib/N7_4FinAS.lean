import IGBlueprint.Lib.N7_4FinAR
import IGBlueprint.Lib.N12_1FinDbl

/-!
# Node 7.4: the profile after the first passes and its reversal

`turn_facts`: the profile beyond the first arcs may be reversed. `zero_two`, `zero_one`: beyond the arcs of
the second passes no wall is left. `one_core`: two payoffs with the same means over the last region have the
same means over the first line and the walks in its pocket, for one required side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile}

/-! ### Reversal of the profile -/

/-- Walls without positive values can be turned around. -/
theorem turn_facts (hq : q.valid) (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0)
    (hn : ∀ d, q.required d → ∀ r, 0 ≤ r → (q.wall d).val r ≤ 0) :
    q.turned.valid ∧ q.turned.endsOK ∧ (∀ d, q.turned.required d → ∀ i, (q.turned.wall d).diff i ≠ 0) ∧
      ∀ d, q.turned.required d → ∀ r, 0 ≤ r → 0 ≤ (q.turned.wall d).val r := by
  have hv : ∀ d, (q.turned.wall d).valid := fun d => flip_valid (hq.1 d.opp)
  have hsg : ∀ d, q.turned.required d → ∀ r, 0 ≤ r → 0 ≤ (q.turned.wall d).val r := fun d hd r hr => by
    have hd := (turned_req d).1 hd
    have hfin : ((fun x : ℝ => x⁻¹) ⁻¹' {x | ∃ m ∈ (q.wall d.opp).steps, m.1 = x}).Finite := by
      refine Set.Finite.preimage (fun x _ y _ e => inv_injective e) ?_
      exact ((q.wall d.opp).steps.map Prod.fst).finite_toSet.subset fun x ⟨m, hm, e⟩ =>
        List.mem_map.2 ⟨m, hm, e⟩
    refine val_all (Q := fun x => 0 ≤ x) hfin (fun r hr h0 => ?_) hr
    have h1 : (q.turned.wall d).val r = -(q.wall d.opp).val r⁻¹ :=
      N7_3Fin.flip_val' (hq.1 d.opp) h0 fun m hm e => hr ⟨m, hm, e⟩
    rw [h1]
    exact neg_nonneg.2 (hn _ hd _ (inv_pos.2 h0).le)
  refine ⟨⟨hv, fun h => hq.2 fun h' => h ?_⟩, fun d hd => ⟨?_, ?_⟩, fun d hd =>
    flip_nz (hq.1 d.opp) (hz _ ((turned_req d).1 hd)), hsg⟩
  · show q.one.map Side.opp = none
    rw [h']; rfl
  · have h1 := hsg d hd 0 le_rfl
    rwa [val_zero (hv d)] at h1
  · have h1 : (q.turned.wall d).top = -(q.wall d.opp).bottom := (N12_1Fin.flip_ends (hq.1 d.opp)).2
    have h2 := hn _ ((turned_req d).1 hd) 0 le_rfl
    rw [val_zero (hq.1 d.opp)] at h2
    rw [h1]; linarith

/-- The profile without walls. -/
def ZP (o : Option Side) (r : ℝ) : Profile := ⟨fun _ => Wall.constant 0, o, r⟩

theorem const_nz (x : ℝ) : ∀ i, (Wall.constant x).diff i ≠ 0 :=
  (N7_3Fin.diff_iff _).2 fun m hm => by simp [Wall.constant] at hm

theorem zero_of {A : Curve} (hT : Thr k s q A)
    (h0 : ∀ d, q.required d → ∀ r, 0 ≤ r → ((thr s q A).wall d).val r = 0) : thr s q A = ZP q.one q.r := by
  have h : (thr s q A).wall = fun _ => Wall.constant 0 := by
    funext d
    by_cases hd : q.required d
    · exact wall_ext (hT.valid.1 d) N9_4Fin.zero_valid (hT.nz d hd) (const_nz 0) fun r hr => by
        rw [h0 d hd r hr, N9_4Fin.val_const]
    · exact ite_eq_right hd
  show (⟨(thr s q A).wall, q.one, q.r⟩ : Profile) = _
  rw [h]; rfl

/-- What holds for the values of the other wall holds beyond an arc. -/
theorem thr_other {A : Curve} (hT : Thr k s q A) (hs : q.required s.opp) {Q : ℝ → Prop}
    (h : ∀ r, 0 ≤ r → Q ((q.wall s.opp).val r)) : ∀ r, 0 ≤ r → Q (((thr s q A).wall s.opp).val r) := fun r hr => by
  obtain ⟨S, hS, hval⟩ := hT.opp hs
  exact val_all hS (fun r hr h0 => by rw [hval r hr h0]; exact h _ (abs_nonneg _)) hr

/-- A wall without negative values disappears beyond its arc. -/
theorem thr_zero {A : Curve} (hT : Thr k s q A) (h : ∀ r, 0 ≤ r → 0 ≤ (q.wall s).val r) :
    ∀ r, 0 ≤ r → ((thr s q A).wall s).val r = 0 := fun r hr => by
  rcases hT.old r hr with h1 | ⟨r', h1, h2⟩
  · exact h1
  · exact le_antisymm (hT.np r hr) (h2 ▸ h r' h1)

/-! ### The walks in the pocket -/

/-- The walks of a pair of arcs, the second one read in the region between the line and the first. -/
def wp (s : Side) (q : (Curve × Curve) × Curve) : WalkPair :=
  (q.1.2, imgB (bk (N3_2.fillChart (gB s q.1) ∘ exchange), q.2))

theorem measurable_wp : Measurable (wp s) := by
  refine (measurable_snd.comp measurable_fst).prodMk
    (measurable_imgB.comp (Measurable.prodMk (measurable_bk.comp (Measurable.of_eval fun z => ?_)) measurable_snd))
  exact N7_3Fin.measurable_fillChart.comp (((measurable_gB s).comp measurable_fst).prodMk measurable_const)

theorem GP_wp (Φ : Curve × WalkPair → ℝ≥0∞) (q : (Curve × Curve) × Curve) : GP s Φ q = Φ (q.1.1, wp s q) := rfl

/-- **The walks on one side**, one after the other. -/
theorem side_lint (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {h : WalkPair → ℝ≥0∞} (hh : Measurable h) {M : Curve} (hM : Line M)
    (hg : M ∈ Gd s) : ∫⁻ x, h x ∂bufferedWalks k s (q.wall s) M =
      ∫⁻ A, ∫⁻ D, h (wp s ((M, A), D)) ∂Dnk k s (q.wall s) (M, A) ∂Upk k s q M := by
  have h1 : Measurable fun p : Curve × WalkPair => h p.2 := hh.comp measurable_snd
  rw [Upk_eq hk hq he hs hz hM hg]
  exact buf_lint hk (hq.1 s) h1 hM hg

/-- **The second walk, read from the reversed line.** -/
theorem beh_walk (hk : ordinary k) {u w : Wall} {A m : Curve} {f : SphereMap} (H : Beh s u f A w) (hm : Line m)
    (hg : m ∈ Gd s) {h : WalkPair → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ D, h (wp s ((m.map f, A), D)) ∂Dnk k s u (m.map f, A) =
      ∫⁻ D, h (A, imgB (bk (f ∘ exchange), D)) ∂UU k s.opp (uini k s.opp w.flip (changeEnds m)) :=
  beh_turn hk H hm hg (Φ := fun p => h p.2) (hh.comp measurable_snd)

/-- The line in the region is the image of the reversed line. -/
theorem img_ends {f : SphereMap} (hf : Emb f) {m : Curve} (hm : Line m) :
    imgB (bk f, changeEnds (changeEnds m)) = m.map f := by
  rw [N6_5Fin.changeEnds_invol, imgB_bk hf.cont hm.sub]

theorem measurable_ends : Measurable fun c : Curve => imgB (bk (id : SphereMap), changeEnds c) :=
  (measurable_img _).comp N17_2Rev.measurable_changeEnds

/-! ### One required side -/

/-- **One required side**: the exposure of both arcs before the line. -/
theorem one_core (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (h1 : ∀ d, q.required d ↔ d = s) (hz : ∀ i, (q.wall s).diff i ≠ 0) {G G' : Curve × WalkPair → ℝ≥0∞}
    (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ A C, Side1 s A (incident A s.opp.sign) → Side1 s.opp C (incident C s.opp.opp.sign) →
      ∫⁻ m, G (imgB (bk (ret s A), changeEnds (m.map (ret s.opp C))), (A, imgB (bk (ret s A ∘ exchange), C)))
        ∂(ZP (q.one.map Side.opp) q.r).restricted k =
      ∫⁻ m, G' (imgB (bk (ret s A), changeEnds (m.map (ret s.opp C))), (A, imgB (bk (ret s A ∘ exchange), C)))
        ∂(ZP (q.one.map Side.opp) q.r).restricted k) :
    ∫⁻ M, ∫⁻ x, G (M, x) ∂bufferedWalks k s (q.wall s) M ∂q.restricted k =
      ∫⁻ M, ∫⁻ x, G' (M, x) ∂bufferedWalks k s (q.wall s) M ∂q.restricted k := by
  have hs : q.required s := (h1 s).2 rfl
  let I (G : Curve × WalkPair → ℝ≥0∞) (p : Curve × Curve) : ℝ≥0∞ :=
    ∫⁻ D, G (p.1, wp s (p, D)) ∂Dnk k s (q.wall s) p
  have hI : ∀ {G : Curve × WalkPair → ℝ≥0∞}, Measurable G → Measurable (I G) := fun {G} hG =>
    Measurable.lintegral_kernel_prod_right' (κ := Dnk k s (q.wall s))
      (f := fun x : (Curve × Curve) × Curve => G (x.1.1, wp s x))
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_wp))
  have form : ∀ {G : Curve × WalkPair → ℝ≥0∞}, Measurable G →
      ∫⁻ M, ∫⁻ x, G (M, x) ∂bufferedWalks k s (q.wall s) M ∂q.restricted k =
        ∫⁻ M, ∫⁻ A, I G (M, A) ∂Upk k s q M ∂q.restricted k := fun {G} hG => by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_res hk hq he] with M hM
    exact side_lint hk hq he hs hz (hG.comp measurable_prodMk_left) hM.1 (hM.2 s hs)
  rw [form hG, form hG']
  refine up_swapU hk (hPL s) hq he hs hz (hI hG) (hI hG') fun A hA => ?_
  -- the region beyond the first arc, turned around
  set q₁ := thr s q A with hq₁
  have hn₁ : ∀ d, q₁.required d → ∀ r, 0 ≤ r → (q₁.wall d).val r ≤ 0 := fun d hd => by
    rw [(h1 d).1 hd]; exact hA.np
  obtain ⟨t1, t2, t3, t4⟩ := turn_facts hA.valid hA.nz hn₁
  set T := q₁.turned with hTd
  have hsT : T.required s.opp := (turned_req s.opp).2 (by rw [opp_opp]; exact hs)
  have hwT : T.wall s.opp = (q₁.wall s).flip := by
    show (q₁.wall s.opp.opp).flip = _
    rw [opp_opp]
  obtain ⟨a, -, ha⟩ := rev_restricted hk hA.valid hA.ends t1 t2
  have hE : Emb (ret s A) := hA.side.emb
  have hB := beh_self hA hs
  let W (G : Curve × WalkPair → ℝ≥0∞) (p : Curve × Curve) : ℝ≥0∞ :=
    G (imgB (bk (ret s A), changeEnds p.1), (A, imgB (bk (ret s A ∘ exchange), p.2)))
  have hW : ∀ {G : Curve × WalkPair → ℝ≥0∞}, Measurable G → Measurable (W G) := fun {G} hG =>
    measurable_turF hG
  have turn : ∀ {G : Curve × WalkPair → ℝ≥0∞}, Measurable G →
      ∫⁻ m, I G (m.map (ret s A), A) ∂q₁.restricted k =
        a * ∫⁻ m, ∫⁻ D, W G (m, D) ∂Upk k s.opp T m ∂T.restricted k := fun {G} hG => by
    have hH : Measurable fun m => ∫⁻ D, W G (m, D) ∂Upk k s.opp T m :=
      Measurable.lintegral_kernel_prod_right' (κ := Upk k s.opp T) (f := W G) (hW hG)
    have h2 : ∫⁻ m, ∫⁻ D, W G (m, D) ∂Upk k s.opp T m ∂(q₁.restricted k).map changeEnds =
        a * ∫⁻ m, ∫⁻ D, W G (m, D) ∂Upk k s.opp T m ∂T.restricted k := by
      rw [ha, lintegral_smul_measure]; rfl
    rw [← h2, lintegral_map hH N17_2Rev.measurable_changeEnds]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_res hk hA.valid hA.ends] with m hm
    obtain ⟨e1, e2⟩ := ends_line hm.1 (hm.2 s hs)
    refine (beh_walk hk hB hm.1 (hm.2 s hs) (h := fun x => G (m.map (ret s A), x))
      (hG.comp measurable_prodMk_left)).trans ?_
    rw [Upk_eq hk t1 t2 hsT (t3 _ hsT) e1 e2, hwT]
    refine lintegral_congr fun D => ?_
    show _ = G (imgB (bk (ret s A), changeEnds (changeEnds m)), _)
    rw [img_ends hE hm.1]
  rw [turn hG, turn hG']
  congr 1
  refine up_swapU hk (hPL s.opp) t1 t2 hsT (t3 _ hsT) (hW hG) (hW hG') fun C hC => ?_
  have hZ : thr s.opp T C = ZP (q.one.map Side.opp) q.r := zero_of hC fun d hd => by
    have h2 := (h1 _).1 ((turned_req d).1 hd)
    have h3 : d = s.opp := by rw [← h2, opp_opp]
    rw [h3]
    exact thr_zero hC (t4 _ hsT)
  rw [hZ]
  exact h A C hA.side hC.side

end IGBlueprint.Lib.N7_4Fin
