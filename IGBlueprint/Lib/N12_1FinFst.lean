import IGBlueprint.Lib.N12_1FinCur
import IGBlueprint.Lib.N12_1FinRef
import IGBlueprint.Lib.N7_3FinRec

/-!
# Node 12.1: the germ of the first piece of a pass

`fst_null`: a germ event which is null for the reference germ at the root is null for the first piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_3Fin (pieceOf)

variable {k : ℝ} {s : Side} {v : Wall}

/-! ### The path of a sampled stage -/

theorem smp_stage (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h => smp k (w, h)) = stageLaw k w := by
  have hm : Measurable fun h : HField => smp k (w, h) :=
    (measurable_smp k).comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable fun h : HField => (smp k (w, h), h) := hm.prodMk measurable_id
  rw [← N15_6.coupled_fst hk.1 hw.1, ← smp_law hk hw, Measure.map_map measurable_fst hm2]
  rfl

theorem smp_ae (hk : ordinary k) {w : Word} (hw : w.ready) {p : Curve → Prop}
    (h : ∀ᵐ c ∂chordal k w, p c) : ∀ᵐ g ∂w.field k, p (smp k (w, g)).path := by
  have hm : Measurable fun h : HField => smp k (w, h) :=
    (measurable_smp k).comp (measurable_const.prodMk measurable_id)
  have h1 := ae_of_ae_map (N61_1.aemeasurable_path_of (N2_6.isStageLaw_stageLaw hk.1 hw.1)) h
  rw [← smp_stage hk hw] at h1
  exact ae_of_ae_map hm.aemeasurable h1

/-! ### The root germ of the word of a pass -/

theorem sym_id_r {R : ℝ} (hR : 0 < R) : Sym R id where
  pos := hR
  diff := differentiableOn_id
  inj := injOn_id _
  real x _ := by simp
  up z _ h := h
  zero := rfl

theorem const_valid (b : ℝ) : (Wall.constant b).valid :=
  (valid_iff _).2 ⟨List.Pairwise.nil, by simp [Wall.constant]⟩

theorem adS_word (k : ℝ) (s : Side) (b : ℝ) : adS k s (-2 + b) = chordal k (gw s [(0, avoid k)] (Wall.constant b)) := by
  cases s <;> rfl

theorem root_null (hk : ordinary k) (hv : v.valid) (hb : 0 < v.bottom) {N : Set Curve} (hN : Tl stubSeq N)
    (h0 : refI k s v.bottom N = 0) : ∀ᵐ c ∂chordal k (passWord k s v), c ∉ N := by
  have hl := opp_avoid k s
  have hc := const_valid v.bottom
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ m ∈ v.steps, r < m.1 := by
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ v.steps}, r < m.1 := by
      rw [(List.finite_toSet v.steps).eventually_all]
      exact fun m hm => nhdsWithin_le_nhds (gt_mem_nhds (((valid_iff v).1 hv).2 m hm))
    obtain ⟨r, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h4⟩
  have hsm : ∀ {u : Wall}, (∀ m ∈ u.steps, r < m.1) → ∀ x : ℝ, |x| < r →
      (x ∈ (gw s [(0, avoid k)] u).marks ↔ x = 0) := fun {u} hu x hx => by
    refine ⟨fun h => ?_, fun h => N6_4Fin.mem_marks.2 (.inl h)⟩
    have key : ∀ σ : Side, ∀ m ∈ (gw s [(0, avoid k)] u).atSide σ, m.1 = x → x = 0 := by
      rintro σ m hm rfl
      rcases side_cases s σ with rfl | rfl
      · rw [(gw_side σ _ u).1] at hm
        rcases List.mem_cons.1 hm with h | h
        · exact congrArg Prod.fst h
        · obtain ⟨m', h1, h2⟩ := List.mem_map.1 h
          rw [← congrArg Prod.fst h2, sgn_abs] at hx
          exact absurd (lt_of_abs_lt hx) (not_lt.2 (hu m' h1).le)
      · rw [(gw_side s _ u).2] at hm
        rw [List.mem_singleton.1 hm]
    rcases N6_4Fin.mem_marks.1 h with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact h
    · exact key .left m hm h
    · exact key .right m hm h
  have hcs : ∀ m ∈ (Wall.constant v.bottom).steps, r < m.1 := by simp [Wall.constant]
  have hN' : chordal k (gw s [(0, avoid k)] v) {c | c.map id ∈ N} = 0 := by
    refine loc_null hk.1 ((gw_ready hk hl hv).2 hb) ((gw_ready hk hl hc).2 hb) (sym_id_r hr)
      (fun x hx => ⟨?_, fun hx' => ?_⟩) continuous_id continuous_id (injOn_id _) (injOn_id _)
      (fun _ _ _ => rfl) hN ?_
    · rw [hsm hr1 x hx]
      exact (hsm hcs x hx).symm
    · have hx0 : x ≠ 0 := fun h => hx' ((hsm hr1 x hx).2 h)
      have hxc : x ∉ (gw s [(0, avoid k)] (Wall.constant v.bottom)).marks := fun h => hx0 ((hsm hcs x hx).1 h)
      show (gw s [(0, avoid k)] v).heights k x = (gw s [(0, avoid k)] (Wall.constant v.bottom)).heights k x
      obtain ⟨σ, hσ⟩ := N9_3Fin.sign_pos_or hx0
      have hn : ∀ {w : Word}, x ∉ w.marks → ∀ m ∈ w.atSide σ, m.1 ≠ x := fun {w} h m hm e => h (by
        refine N6_4Fin.mem_marks.2 (.inr ?_)
        cases σ
        · exact .inl ⟨m, hm, e⟩
        · exact .inr ⟨m, hm, e⟩)
      rw [heights_cum (gw_ordered hl hv) σ hσ (hn hx'), heights_cum (gw_ordered hl hc) σ hσ (hn hxc)]
      congr 2
      obtain ⟨a1, a2⟩ := gw_cum s [(0, avoid k)] hv hσ.le
      obtain ⟨b1, b2⟩ := gw_cum s [(0, avoid k)] hc hσ.le
      have hxs : σ.sign * x < r := by
        refine lt_of_abs_lt ?_
        rw [sgn_abs]; exact hx
      rcases side_cases s σ with rfl | rfl
      · rw [a1, b1, ← val_const hσ.le fun m hm h' => by linarith [hr1 m hm, h'.2],
          ← val_const hσ.le fun m hm h' => by linarith [hcs m hm, h'.2], N8_1Fin.val_zero hv, N8_1Fin.val_zero hc]
        rfl
      · rw [a2, b2]
    · unfold refI at h0
      rw [ite_eq_left hb, adS_word] at h0
      simpa [N61_1.map_id_curve] using h0
  rw [passWord_gw k s hv]
  exact measure_mono_null (fun c hc => by
    show c.map id ∈ N
    rw [N61_1.map_id_curve]; exact not_not.1 hc) hN'

/-- A segment of the ray has the germ of the ray. -/
theorem line_rel {x : ℝ} (hx : 0 < s.sign * x) : Rel stubSeq (linePiece 0 x) (alongRay s) := by
  obtain ⟨h1, h2, h3⟩ := trav_translate hx
  have hr := ray_good s
  refine rel_of_near h2 hr.1 (h1.walk.start.trans hr.2.1.symm) ?_
  rw [h1.walk.start, h3, alongRay_trace]
  have hU : IsOpen (pt '' {z : ℂ | s.sign * z.re < s.sign * x}) :=
    OnePoint.isOpenMap_coe _ (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
  filter_upwards [hU.mem_nhds ⟨0, by simpa using hx, rfl⟩] with p hp
  obtain ⟨z, hz, rfl⟩ := hp
  constructor
  · rintro ⟨y, hy, e⟩; exact .inr ⟨y, hy.1, e⟩
  · rintro (h | ⟨y, hy, e⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · refine ⟨y, ⟨hy, ?_⟩, e⟩
      have : z = (y : ℂ) := pt_inj e.symm
      rw [this] at hz
      have hz' : s.sign * ((y : ℝ) : ℂ).re < s.sign * x := hz
      rw [Complex.ofReal_re] at hz'
      exact hz'.le

theorem ray_not {b : ℝ} (hb : ¬ 0 < b) {N : Set Curve} (hN : MeasurableSet N) (h0 : refI k s b N = 0) :
    alongRay s ∉ N := fun hm => by
  unfold refI at h0
  rw [ite_eq_right hb, Measure.dirac_apply' _ hN, indicator_of_mem hm] at h0
  exact one_ne_zero h0

/-- The first piece along a wall with nonpositive bottom. -/
theorem fst_ray (hk : ordinary k) (hv : v.valid) (hb : ¬ 0 < v.bottom) (h : HField) :
    Rel stubSeq (fstPiece (upPass k s v h)) (alongRay s) := by
  have hr : ¬ (passWord k s v).ready := fun hr => hb ((N8_4Fin.pw_ready hk s hv).1 hr)
  have e : fstPiece (upPass k s v h) = if (passWord k s v).sites s ∩ s.ray = ∅ then alongRay s else
      linePiece 0 (nextMark (passWord k s v) s) := ite_eq_right hr
  rw [e]
  split_ifs with hE
  · exact Rel.refl _
  · obtain ⟨h1, -⟩ := nextMark_spec hE
    exact line_rel (Finset.mem_filter.1 h1).2

/-- **The germ of the first piece.** -/
theorem fst_null (hk : ordinary k) (hv : v.valid) {N : Set Curve} (hN : Tl stubSeq N)
    (h0 : refI k s v.bottom N = 0) : ∀ᵐ h ∂(passWord k s v).field k, fstPiece (upPass k s v h) ∉ N := by
  by_cases hb : 0 < v.bottom
  · have hr : (passWord k s v).ready := (N8_4Fin.pw_ready hk s hv).2 hb
    filter_upwards [smp_ae hk hr (root_null hk hv hb hN h0)] with h hh
    have e : fstPiece (upPass k s v h) = (smp k (passWord k s v, h)).path := by
      unfold smp
      rw [ite_eq_left hr]
      exact ite_eq_left hr
    rw [e]; exact hh
  · refine Eventually.of_forall fun h hm => ray_not hb (hN.measurable flt_st) h0 ?_
    exact (hN.inv (fst_ray hk hv hb h)).1 hm

end IGBlueprint.Lib.N12_1Fin
