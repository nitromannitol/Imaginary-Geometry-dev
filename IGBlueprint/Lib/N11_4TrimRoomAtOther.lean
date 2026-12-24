import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4TrimChoiceFar
import IGBlueprint.Lib.N11_4TrimTails
import IGBlueprint.Lib.N11_4TrimEnds
import IGBlueprint.Lib.N11_4TrimChoiceOffA

/-! # Node 11.4: the region of the trimmed record reaches the other end

The path runs in the coordinates of the chord: the middle box of the other end, then the reference completion `r` of
one of its crossings (`Models.routed`) until it is deeper than the cuts, then the level ray from there to the end.
It meets no flank of the trimmed record and no closing of either end. No statement about an explored curve is used. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart

namespace Choice

namespace AtOtherProof

theorem turnTurn (e : End) (p : Sph) : e.turn (e.turn p) = p := OffAProof.turn_turn' e p

theorem turnCont (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem turnZeroFix (r : ℝ) (e : End) : dilation r (e.turn (pt 0)) = e.turn (pt 0) := by
  have h0 : dilation r (pt 0) = pt 0 := by
    show ((((r : ℂ) * 0 : ℂ)) : Sph) = ((0 : ℂ) : Sph)
    rw [mul_zero]
  cases e
  · exact h0
  · have h1 : End.turn .top (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    rw [h1]
    rfl

theorem zeroNotHalf : (pt 0 : Sph) ∉ half := by
  rintro ⟨w, hw, h⟩
  have : w = 0 := OnePoint.coe_injective h
  rw [this] at hw
  exact lt_irrefl (0 : ℝ) hw

theorem dil_zero_not_half (x : Sph) : dilation 0 x ∉ half := by
  induction x using OnePoint.rec with
  | infty =>
    rintro ⟨w, -, h⟩
    exact OnePoint.coe_ne_infty w h
  | coe v =>
    have z0 : dilation 0 (v : Sph) = pt 0 := by
      show ((((0 : ℝ) : ℂ) * v : ℂ) : Sph) = ((0 : ℂ) : Sph)
      rw [Complex.ofReal_zero, zero_mul]
    rw [z0]
    exact zeroNotHalf

theorem zeroClosure : (pt 0 : Sph) ∈ closure half := by
  have h : (0 : ℂ) ∈ closure {w : ℂ | 0 < w.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

/-- The depth of a point of the half plane, seen from the end. -/
theorem depth_turn (e : End) {w : ℂ} (hw : 0 < w.im) : e.sign * level (e.turn (pt w)) = -Real.log ‖w‖ := by
  have hz : e.turn (pt w) ∈ half := OffAProof.turn_mem_half e ⟨w, hw, rfl⟩
  have w0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hw
    exact lt_irrefl (0 : ℝ) hw
  have key : ∀ d : ℝ, d < e.sign * level (e.turn (pt w)) ↔ d < -Real.log ‖w‖ := by
    intro d
    rw [← mem_near_iff e d hz, OffAProof.near_eq, mem_preimage, turnTurn]
    have h1 : (pt w : Sph) ∈ (fun w : ℂ => (w : Sph)) '' Metric.ball 0 (Real.exp (-d)) ↔ ‖w‖ < Real.exp (-d) := by
      constructor
      · rintro ⟨v, hv, h⟩
        have : v = w := OnePoint.coe_injective h
        rw [← this]
        exact mem_ball_zero_iff.1 hv
      · exact fun h => ⟨w, mem_ball_zero_iff.2 h, rfl⟩
    rw [h1, ← Real.log_lt_iff_lt_exp w0]
    constructor <;> intro h <;> linarith
  exact eq_of_forall_lt_iff key

theorem turn_coords (e : End) {z : Sph} (hz : z ∈ half) :
    ∃ w : ℂ, 0 < w.im ∧ z = e.turn (pt w) ∧ e.sign * level z = -Real.log ‖w‖ := by
  obtain ⟨w, hw, h⟩ := OffAProof.turn_mem_half e hz
  have ez : z = e.turn (pt w) := by
    rw [show (pt w : Sph) = e.turn z from h, turnTurn]
  exact ⟨w, hw, ez, by rw [ez]; exact depth_turn e hw⟩

/-- The closure of the part beyond a level is beyond every smaller level. -/
theorem closureNear (e : End) {d d' : ℝ} (h : d' < d) : closure (e.near d) ⊆ e.near d' := by
  intro z hz
  obtain ⟨e', he⟩ : ∃ e' : End, e' ≠ e := by
    cases e
    · exact ⟨.top, by decide⟩
    · exact ⟨.bottom, by decide⟩
  set m : ℝ := (d + d') / 2 with hm
  have dj : Disjoint (e'.near (-d)) (e.near d) := near_opp he (by linarith)
  have nz : z ∉ e'.near (-d) := (dj.closure_right (isOpen_endNear _ _)).notMem_of_mem_right hz
  by_cases on : z ∈ extendedLevel e m
  · exact level_near e (by linarith) on
  · rcases near_or_near he on with k | k
    · exact near_mono e (by linarith) k
    · exact absurd (near_mono e' (by linarith) k) nz

theorem firstLe {c : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ unitInterval) (h : c.run t ∈ A) : c.firstTime A ≤ t := by
  refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, h⟩)
  rintro x (rfl | hx)
  exacts [zero_le_one, hx.1.1]

/-- A link between two points of the middle of the gate stays on it. -/
theorem link_sub {B : EndBox} (hB : B.valid) (e : End) (d : ℝ) {p q : Sph}
    (hp : p ∈ dilation (Real.exp (e.sign * d)) '' vMid B) (hq : q ∈ dilation (Real.exp (e.sign * d)) '' vMid B) :
    link B e d p q ⊆ dilation (Real.exp (e.sign * d)) '' vMid B := by
  obtain ⟨w₀, hw₀, rfl⟩ := hp
  obtain ⟨w₁, hw₁, rfl⟩ := hq
  rintro _ ⟨u, hu, rfl⟩
  have back : ∀ (x : ℝ) (w : Sph), dilation (Real.exp (-x)) (dilation (Real.exp x) w) = w := fun x w => by
    have := undil (-x) w
    rwa [neg_neg] at this
  refine ⟨vPoint B (vHeight B w₀) (vHeight B w₁) u, vSeg_mid hB hw₀ hw₁ ⟨u, hu, rfl⟩, ?_⟩
  unfold linkPoint gateHeight
  rw [back, back]

/-- What lies behind the cuts of one end is not far from deep there. -/
theorem behind_depth {J : Junction} (hJ : J.OK) (s : Side) {P : Piece} (hP : J.flank .redraw s = some P) (D : ℝ)
    {q : Sph} (hq : q ∈ half) (h : q ∈ behind J .redraw s D ∪ closure (J.e.near (D + 8 * J.L))) :
    D - 5 * J.L < J.e.sign * level q := by
  have pos := hJ.pos
  have wall : J.e.wallValue (J.p.wall s) ≠ 0 ∧ P = J.edgePiece s := by
    simp only [Junction.flank] at hP
    split at hP
    · exact ⟨by assumption, (Option.some.inj hP).symm⟩
    · exact absurd hP (by simp)
  obtain ⟨hwall, ePs⟩ := wall
  obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
  have off := (off_bounds hJ .redraw).2.2 s P hP
  have off0 : 0 ≤ P.off := off.1.1
  rcases h with h | h
  swap
  · exact (mem_near_iff _ _ hq).1 (closureNear J.e (by linarith) h)
  have bh : behind J .redraw s D = dilation (Real.exp (J.e.sign * (D + P.off))) ''
      (vMid P.X.B ∪ closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace)) := by
    unfold behind
    rw [hP]
    rfl
  rw [bh] at h
  obtain ⟨w, hw, rfl⟩ := h
  have wh : w ∈ half := (dilation_exp_mem_half _ _).1 hq
  rw [depth_dil J.e _ wh]
  rcases hw with hw | hw
  · have wa : w ∈ P.X.B.area := by
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, hv.1, rfl⟩
    have := (depth_box J.e hB hA wa).1
    linarith
  · have thr : Through P.X.broad J.e J.L 12 := by
      subst ePs
      exact hJ.models.edgeThrough J.h s hwall
    have sub : (⋃ r ∈ {r | Way P.X J.e r}, r.trace) ⊆ J.e.near (-(4 * J.L)) := by
      refine iUnion₂_subset fun r hr z hz => ?_
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (follows_sub _ hr.2.2.2.1 hz)
      exact thr.banks k hk ⟨hzk, hr.1 hz⟩
    have := (mem_near_iff _ _ wh).1 (closureNear J.e (d' := -(5 * J.L)) (by linarith) (closure_mono sub hw))
    linarith

/-- A trimmed flank lies on the part of the flank beyond its cut at the second end. -/
theorem trim_beyond₁ {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) {κ : Shape} (a₀ : J₀.allows κ) (a₁ : J₁.allows κ)
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) : ((trim J₀ J₁ κ x).2.1 t).trace ⊆
      closure ((x.c t).trace \ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace) := by
  have sub0 := trim_beyond E a₀ a₁ ok hs t
  have f0 := flankAt₀ ok hs t
  have f1 := flankAt₁ ok hs t
  have c0 := cut_mem E.ok₀ a₀ f0
  have c1 := cut_mem E.ok₁ a₁ f1
  obtain ⟨τ0, τ00, -, fin0, ebey0⟩ := beyond_facts E.ok₀ f0.simple f0.chord f0.ok
  obtain ⟨τ1, τ10, -, fin1, ebey1⟩ := beyond_facts E.ok₁ f1.simple f1.chord f1.ok
  obtain ⟨i, hi, j, hj, ei, ej, tb⟩ := between_trace (x.c t) c0.2 c1.2
  have et := trim_eq E a₀ a₁ ok hs t
  rw [tb] at et
  set c := x.c t with hc
  set M := closure (c.trace \ (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace) with hM
  set a := J₀.e.outward c with ha
  set b := a.rev with hb
  have as' : a.Simple := outward_simple f0.simple J₀.e
  have at' : a.trace = c.trace := outward_trace J₀.e c
  have bs : b.Simple := N14_1.simple_rev as'
  have bt : b.trace = c.trace := by rw [hb, N14_1.trace_rev_eq, at']
  have pM : IsPreconnected M := by
    rw [ebey1]
    exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono (Icc_subset_Icc le_rfl τ10.2))
  have sM : M ⊆ c.trace := by
    rw [ebey1]
    rintro _ ⟨u, hu, rfl⟩
    have : (J₁.e.outward c).rev.run u ∈ (J₁.e.outward c).rev.trace := ⟨u, ⟨hu.1, hu.2.trans τ10.2⟩, rfl⟩
    rwa [N14_1.trace_rev_eq, outward_trace] at this
  have p1M : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ M := by
    rw [ebey1, fin1]
    exact ⟨τ1, ⟨τ10.1, le_rfl⟩, rfl⟩
  have p1B : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ b.run '' Icc 0 τ0 := by
    have m : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ ((trim J₀ J₁ κ x).2.1 t).trace := by
      rw [et]
      exact ⟨j, right_mem_uIcc, ej⟩
    have := sub0 m
    rw [show beyond J₀ κ x t = b.run '' Icc 0 τ0 from ebey0] at this
    exact this
  -- the far end of the second end is the end point of the first
  have opp : J₁.e.turn pole = J₀.e.turn (pt 0) := by
    have ne := E.other
    have h1 : End.turn .top pole = pt 0 := by
      have := turnTurn .top (pt 0)
      have h0 : End.turn .top (pt 0) = pole := by
        show dilation (-1) (invert (pt 0)) = pole
        rw [show invert (pt 0) = pole from if_pos rfl]
        rfl
      rwa [h0] at this
    have h0 : End.turn .top (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    cases k0 : J₀.e <;> cases k1 : J₁.e
    · exact absurd (k0.trans k1.symm) ne
    · exact h1
    · exact h0.symm
    · exact absurd (k0.trans k1.symm) ne
  have farM : b.run 1 ∈ M := by
    have e1 : b.run 1 = J₀.e.turn (pt 0) := (rev_finish' a).trans (outward_ends J₀.e f0.chord).1
    have e2 : (J₁.e.outward c).rev.run 0 = J₁.e.turn pole :=
      (N1_1J.part_start _ 1 0).trans (outward_ends J₁.e f1.chord).2
    rw [ebey1, e1, ← opp, ← e2]
    exact ⟨0, ⟨le_rfl, τ10.1⟩, rfl⟩
  have p0M : (c.cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∈ M := by
    obtain ⟨u, hu, eu⟩ := p1B
    have u01 : u ∈ unitInterval := ⟨hu.1, hu.2.trans τ00.2⟩
    have sub := sub_min bs pM (bt.symm ▸ sM) u01 N11_3Fin.I1 (eu ▸ p1M) farM
    rw [fin0]
    exact sub ⟨τ0, by rw [uIcc_of_le u01.2]; exact ⟨hu.2, τ00.2⟩, rfl⟩
  rw [et]
  exact sub_min f0.simple pM sM hi hj (ei ▸ p0M) (ej ▸ p1M)

end AtOtherProof

open AtOtherProof

set_option maxHeartbeats 2000000 in
/-- **The region of the trimmed record reaches the other end**, once the middle box of the other end has a
crossing. -/
theorem atOther_of : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    (J₁.box .redraw).F.K.Nonempty →
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      J₁.e.turn (pt 0) ∈ closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st hr₀ hr₁ hρ hF x ok hs
  have hJ₀ := st.ends.ok₀
  have hJ := st.ends.ok₁
  have pos := hJ.pos
  have scale := st.ends.scale
  set z := trim J₀ J₁ .redraw x with hz
  set s := midS J₁ .redraw z with hsdef
  set e := J₁.e with he
  set off := (J₁.box .redraw).off with hoff
  set t : ℝ := ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L with ht
  set D := x.D₁ with hD
  set H := D + off with hH
  set g : Sph → Sph := dilation (Real.exp s) with hg
  set u : Sph → Sph := dilation (Real.exp (e.sign * H)) with hu
  have gcont : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have ucont : Continuous u := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have ginj : Function.Injective g := (N14_2.dilationHomeo (Real.exp_pos s)).injective
  have gu : ∀ q, g (u q) = q := by
    intro q
    have es : e.sign * H = -s := by
      rw [hsdef]
      change e.sign * H = - -(J₁.e.sign * (x.D₁ + (J₁.box .redraw).off))
      rw [neg_neg]
    rw [hg, hu]
    simp only [es]
    exact undil s q
  have ghalf : ∀ q, g q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half s q
  have uhalf : ∀ q, u q ∈ half ↔ q ∈ half := fun q => dilation_exp_mem_half _ q
  have udep : ∀ q ∈ half, e.sign * level (u q) = e.sign * level q + H := fun q hq => depth_dil e H hq
  have off0 : 0 ≤ off := (off_bounds hJ .redraw).1.1
  have off1 : off ≤ J₁.L := (off_bounds hJ .redraw).1.2
  have offa : off = (J₁.a : ℝ) * J₁.L := rfl
  have t0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) pos.le
  have t1 : t ≤ J₁.L := by
    have h1 : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    calc t ≤ 1 * J₁.L := mul_le_mul_of_nonneg_right h1 pos.le
      _ = J₁.L := one_mul _
  have offt : off ≤ t := by
    rw [offa, ht]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left J₁.a J₁.b) pos.le
  -- the middle box
  obtain ⟨-, -, eB, -, hA, -⟩ := box_facts hJ (κ := .redraw) trivial
  set B := (J₁.box .redraw).F.box with hBd
  have hB : B.valid := (box_valid hJ (κ := .redraw) trivial).1
  have eBm : B = (J₁.A.mid J₁.i).B := eB
  have hBm : (J₁.A.mid J₁.i).B.valid := eBm ▸ hB
  have hAm : (J₁.A.mid J₁.i).B.area ⊆ band 0 (J₁.L / 2) := by
    have h : (J₁.box .redraw).X.B.area ⊆ band 0 (J₁.L / 2) := hA
    exact h
  have hBhalf : B.area ⊆ half := hB.2.2
  have boxdep : ∀ w ∈ B.area, -(J₁.L / 2) ≤ e.sign * level w ∧ e.sign * level w ≤ J₁.L / 2 := by
    intro w hw
    rw [eBm] at hw
    exact depth_box e hBm hAm hw
  -- a crossing and the models of the two shields
  obtain ⟨x', hx'⟩ := hF
  have hx'm : x' ∈ (J₁.mid J₁.i).K := hx'
  have y_ex : ∀ q : Side, ∃ y : Curve, e.wallValue (J₁.p.wall q) ≠ 0 → y ∈ (J₁.edge J₁.h q).K := by
    intro q
    by_cases hq : e.wallValue (J₁.p.wall q) ≠ 0
    swap
    · exact ⟨x', fun h => absurd h hq⟩
    have hP : J₁.flank .redraw q = some (J₁.edgePiece q) := if_pos hq
    have ok1 := ok.flanks₁ q
    rw [hP] at ok1
    have uses := ok1.1
    exact ⟨_, fun _ => (hJ.models.edgeBox J₁.h q hq).crossing _ uses.1 uses.2.1 uses.2.2⟩
  choose y hy using y_ex
  obtain ⟨r, -, route, -⟩ := hJ.models.routed J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits x' hx'm y hy
  -- its start
  have hstart : x'.start ∈ B.area := by
    have lb := hJ.models.midBox J₁.i
    have v : x'.start ∈ (J₁.mid J₁.i).box.v := (lb.valid.2.2.2.2.2.2.2.1 x' hx'm).2.1
    have v' : x'.start ∈ B.v := v
    obtain ⟨a, ha, ea⟩ := v'
    exact ⟨a, ha.1, ea⟩
  have rstart : r.run 0 = x'.start := route.start
  have rfin : r.run 1 = e.turn (pt 0) := route.finish
  set δ₀ : ℝ := t + 10 * J₁.L - off with hδ₀
  set Z : Set Sph := closure (e.near δ₀) with hZ
  set τ := r.firstTime Z with hτ
  have τ0 : 0 ≤ τ := N2_9.firstTime_nonneg _ _
  have τle : τ ≤ 1 := N2_9.firstTime_le_one _ _
  have end_near : ∀ d : ℝ, r.run 1 ∈ e.near d := fun d => rfin ▸ start_near e d
  have onZ : r.run τ ∈ Z :=
    run_firstTime_closed isClosed_closure ⟨_, ⟨1, unitInterval.one_mem, rfl⟩, subset_closure (end_near δ₀)⟩
  have start_dep : e.sign * level (r.run 0) ≤ J₁.L / 2 := rstart ▸ (boxdep _ hstart).2
  have r0half : r.run 0 ∈ half := rstart ▸ hBhalf hstart
  have τpos : 0 < τ := by
    refine lt_of_le_of_ne τ0 fun h => ?_
    rw [← h] at onZ
    have := (mem_near_iff e _ r0half).1 (closureNear e (d' := J₁.L) (by linarith) onZ)
    linarith
  have τlt : τ < 1 := by
    have cont : ContinuousWithinAt r.run unitInterval 1 := N11_3Fin.run_cont r 1 unitInterval.one_mem
    have ev : ∀ᶠ v in 𝓝[Ioo (0 : ℝ) 1] 1, r.run v ∈ e.near δ₀ :=
      (cont.mono Ioo_subset_Icc_self).eventually_mem ((isOpen_endNear e δ₀).mem_nhds (end_near δ₀))
    have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
    obtain ⟨v, hv, v01⟩ := (ev.and self_mem_nhdsWithin).exists
    exact (firstLe (Ioo_subset_Icc_self v01) (subset_closure hv)).trans_lt v01.2
  have rhalf : ∀ v ∈ Icc 0 τ, r.run v ∈ half := by
    intro v hv
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]
      exact r0half
    exact route.inside ⟨v, ⟨h, hv.2.trans_lt τlt⟩, rfl⟩
  have rsub : ∀ v ∈ Icc 0 τ, r.run v ∈ r.trace := fun v hv => ⟨v, ⟨hv.1, hv.2.trans τle⟩, rfl⟩
  have rup : ∀ v ∈ Icc 0 τ, e.sign * level (r.run v) ≤ δ₀ := by
    intro v hv
    by_contra h
    have nv : r.run v ∈ e.near δ₀ := (mem_near_iff e _ (rhalf v hv)).2 (not_le.1 h)
    have vpos : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun h0 => ?_
      rw [← h0] at h
      exact h (start_dep.trans (by linarith))
    have cont : ContinuousWithinAt r.run unitInterval v :=
      N11_3Fin.run_cont r v ⟨hv.1, hv.2.trans τle⟩
    have ev : ∀ᶠ w in 𝓝[Ioo 0 v] v, r.run w ∈ e.near δ₀ :=
      (cont.mono fun w hw => ⟨hw.1.le, hw.2.le.trans (hv.2.trans τle)⟩).eventually_mem
        ((isOpen_endNear e δ₀).mem_nhds nv)
    have : (𝓝[Ioo 0 v] v).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo vpos.ne]; exact right_mem_Icc.2 vpos.le)
    obtain ⟨w, hw, w0⟩ := (ev.and self_mem_nhdsWithin).exists
    have := firstLe (c := r) (A := Z) ⟨w0.1.le, w0.2.le.trans (hv.2.trans τle)⟩ (subset_closure hw)
    exact absurd (w0.2.trans_le hv.2) (not_lt.2 this)
  have τmem : τ ∈ Icc 0 τ := ⟨τ0, le_rfl⟩
  have rτ : e.sign * level (r.run τ) = δ₀ := by
    refine le_antisymm (rup τ τmem) ?_
    by_contra h
    have h := not_le.1 h
    have := (mem_near_iff e _ (rhalf τ τmem)).1
      (closureNear e (d' := (e.sign * level (r.run τ) + δ₀) / 2) (by linarith) onZ)
    linarith
  -- the tubes of the crossing
  have rlonger : (J₁.A.mid J₁.i).longer.follows r := by
    obtain ⟨a, ha, h⟩ := route.room
    refine ⟨a, ha, fun i hi w hw => h i hi w hw ⟨?_, ?_⟩⟩
    · have : sdist w w = 0 := by
        induction w using OnePoint.rec with
        | infty => simp [sdist]
        | coe v => simp [sdist]
      show sdist w w < J₁.δ
      rw [this]
      exact hJ.models.pos
    · have wr : w ∈ r.trace := by
        have le : ∀ i j, i ≤ j → j ≤ (J₁.A.mid J₁.i).longer.n → a i ≤ a j := by
          intro i j ij
          induction ij with
          | refl => exact fun _ => le_rfl
          | step _ ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (ha.2.2 _ hj)
        have i0 : 0 ≤ a i := ha.1 ▸ le 0 i (Nat.zero_le _) hi.le
        have i1 : a (i + 1) ≤ 1 := ha.2.1 ▸ le (i + 1) _ hi le_rfl
        rw [N15_1.trace_part r i0 (ha.2.2 i hi) i1] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨v, ⟨i0.trans hv.1, hv.2.trans i1⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := wr
      rcases eq_or_lt_of_le hv.1 with h0 | h0
      · rw [← h0]
        exact subset_closure r0half
      rcases eq_or_lt_of_le hv.2 with h1 | h1
      · rw [h1, rfin]
        exact OffAProof.turn_mem_closure_half e zeroClosure
      exact subset_closure (route.inside ⟨v, ⟨h0, h1⟩, rfl⟩)
  have rbroad : (J₁.A.mid J₁.i).broad.follows r := hJ.models.narrower J₁.i r rlonger
  have rlow : ∀ v ∈ Icc 0 τ, -(4 * J₁.L) < e.sign * level (r.run v) := by
    intro v hv
    obtain ⟨k, hk, hvk⟩ := mem_iUnion₂.1 (follows_sub _ rbroad (rsub v hv))
    exact (mem_near_iff e _ (rhalf v hv)).1
      ((hJ.models.midThrough J₁.i).1.banks k hk ⟨hvk, subset_closure (rhalf v hv)⟩)
  have rpatch : ∀ v ∈ Icc 0 τ, ∃ k, k + 1 < (J₁.A.mid J₁.i).longer.n ∧ r.run v ∈ (J₁.A.mid J₁.i).longer.patch k := by
    intro v hv
    obtain ⟨k, hk, hvk⟩ := mem_iUnion₂.1 (follows_sub _ rlonger (rsub v hv))
    refine ⟨k, lt_of_le_of_ne (Nat.succ_le_of_lt hk) fun h => ?_, hvk⟩
    have thr := (hJ.models.midThrough J₁.i).2.ends
    have ek : (J₁.A.mid J₁.i).longer.n - 1 = k := by omega
    have last := thr.2.2.1 ⟨ek.symm ▸ hvk, subset_closure (rhalf v hv)⟩
    have := (mem_near_iff e _ (rhalf v hv)).1 last
    have := rup v hv
    push_cast at *
    linarith
  -- the level ray from the end of the piece
  have uτhalf : u (r.run τ) ∈ half := (uhalf _).2 (rhalf τ τmem)
  obtain ⟨ζ, hζ, eζ, dζ⟩ := turn_coords e uτhalf
  have dτ : e.sign * level (u (r.run τ)) = D + t + 10 * J₁.L := by
    rw [udep _ (rhalf τ τmem), rτ]
    rw [hH, hδ₀]
    ring
  set ρ₁ := ‖ζ‖ with hρ₁
  have ρpos : 0 < ρ₁ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hζ
    exact lt_irrefl (0 : ℝ) hζ
  set φ := Complex.arg ζ with hφ
  set ray : ℝ → Sph := fun ρ => e.turn (pt ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) with hray
  have eray : ray ρ₁ = u (r.run τ) := by
    rw [eζ]
    simp only [hray]
    rw [hρ₁, hφ, Complex.norm_mul_exp_arg_mul_I]
  have imray : ∀ ρ : ℝ, 0 < ρ → 0 < ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im := by
    intro ρ hρ0
    have : ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = ((ρ / ρ₁ : ℝ) : ℂ) * ζ := by
      have h : ((ρ₁ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = ζ := by
        rw [hρ₁, hφ, Complex.norm_mul_exp_arg_mul_I]
      have ne : ((ρ₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ρpos.ne'
      rw [← h]
      push_cast
      field_simp
    rw [this, Complex.im_ofReal_mul]
    exact mul_pos (div_pos hρ0 ρpos) hζ
  have rayhalf : ∀ ρ : ℝ, 0 < ρ → ray ρ ∈ half := fun ρ hρ0 => OffAProof.turn_mem_half e ⟨_, imray ρ hρ0, rfl⟩
  have raydep : ∀ ρ : ℝ, 0 < ρ → e.sign * level (ray ρ) = -Real.log ρ := by
    intro ρ hρ0
    simp only [hray]
    rw [depth_turn e (imray ρ hρ0), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  have raydeep : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → D + t + 10 * J₁.L < e.sign * level (ray ρ) := by
    intro ρ hρ0 h
    rw [raydep ρ hρ0, ← dτ, dζ]
    exact neg_lt_neg (Real.log_lt_log hρ0 h)
  -- every point of the path is in the half plane and deeper than the first end reaches
  set Q : Sph → Prop := fun q => q ∈ half ∧ q ∉ ⋃ n, flankSet J₀ J₁ .redraw x₀ z n with hQ
  have common : ∀ q ∈ half, D - 4 * J₁.L < e.sign * level q → ∀ n : Side,
      q ∉ closing J₀ .redraw (x₀.c n) x₀.D₀ z.1.1 n (z.2.1 n) := by
    intro q hq dq n hmem
    cases hP : J₀.flank .redraw n with
    | none =>
      unfold closing at hmem
      rw [hP] at hmem
      exact hmem
    | some P =>
      have f₀ := flankAt₀ st.base st.simple n
      have f := flankAt₀ ok hs n
      have hcp := (cutPoint_trim st.ends st.allows₀ st.allows₁ ok hs n).1
      have inn := closing_behind hJ₀ hP f₀ f hcp hmem
      have deep := behind_depth hJ₀ n hP x.D₀ hq inn
      have opp : J₀.e.sign = -e.sign := by
        have := st.ends.other
        rw [he]
        cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all [End.sign]
      rw [opp, neg_mul] at deep
      have ap := ok.apart
      unfold MidChord.height₀ MidChord.height₁ at ap
      have o0 := (off_bounds hJ₀ .redraw).1.2
      rw [← hoff, ← hD] at ap
      linarith
  have trimin : ∀ n : Side, (z.2.1 n).trace ⊆ (x.c n).trace := fun n =>
    trim_sub st.ends st.allows₀ st.allows₁ ok hs n
  -- the flanks of the trimmed record
  have flank_case : ∀ q ∈ half, D + off - 4 * J₁.L < e.sign * level q → ∀ n : Side, q ∈ (z.2.1 n).trace →
      (∀ P, J₁.flank .redraw n = some P → ∃ m ∈ P.K, dilation (Real.exp (-(e.sign * (D + t)))) q ∈ m.trace) ∧
      (∀ P, J₁.flank .redraw n = some P → e.sign * level q ≤ D + t + 5 * J₁.L) ∧
      J₁.flank .redraw n ≠ none := by
    intro q hq dq n hmem
    have f := flankAt₁ ok hs n
    have hnone : J₁.flank .redraw n ≠ none := by
      intro hP
      have h := f.ok
      rw [hP] at h
      refine not_half_closure_ray n hq (h ⟨trimin n hmem, ?_⟩)
      refine (mem_near_iff e _ hq).2 ?_
      change x.D₁ + (J₁.box .redraw).off - 20 * J₁.L < e.sign * level q
      rw [← hoff, ← hD]
      linarith
    have sub := trim_beyond₁ st.ends st.allows₀ st.allows₁ ok hs n hmem
    have Pof : ∀ P, J₁.flank .redraw n = some P → P.off = t := by
      intro P hP
      simp only [Junction.flank] at hP
      split at hP
      · rw [← Option.some.inj hP]
        rfl
      · exact absurd hP (by simp)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hnone⟩
    · obtain ⟨τ', -, -, -, ebey, -, m, hm, far⟩ := label_beyond (D := x.D₁) hJ hP f.simple f.chord f.ok
      rw [ebey] at sub
      obtain ⟨v, hv, ev⟩ := sub
      have k := far v hv
      rw [ev, Pof P hP] at k
      rcases k with k | k
      · exact ⟨m, hm, k⟩
      exfalso
      apply k
      have h' : dilation (Real.exp (-(e.sign * (D + t)))) q ∈ half := (dilation_exp_mem_half _ _).2 hq
      refine (mem_near_iff e _ h').2 ?_
      rw [show -(e.sign * (D + t)) = e.sign * (-(D + t)) by ring, depth_dil e _ hq]
      linarith
    · have far := label_far hJ hP f.simple f.chord f.ok
      by_contra h
      refine disjoint_left.1 far sub ((mem_near_iff e _ hq).2 ?_)
      change x.D₁ + P.off + 5 * J₁.L < e.sign * level q
      rw [Pof P hP, ← hD]
      exact not_le.1 h
  obtain ⟨x₁, hx₁, -⟩ := st.room₁.1
  have hx₁' : x₁ ∈ J₁.midK J₁.i := hx₁
  have wallP : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      e.wallValue (J₁.p.wall n) ≠ 0 ∧ P = J₁.edgePiece n := by
    intro n P hP
    simp only [Junction.flank] at hP
    split at hP
    · exact ⟨by assumption, (Option.some.inj hP).symm⟩
    · exact absurd hP (by simp)
  -- the closings of the second end: the tail, the ray and the link
  have tail_in : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      ∀ q ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace,
      q ∈ half → (∃ y' ∈ closure (⋃ a ∈ {a | Way P.X e a}, a.trace), q = dilation (Real.exp (e.sign * (D + t))) y') ∧
        e.sign * level q ≤ D + t + 10 * J₁.L := by
    rintro n P hP q ⟨q₀, hq₀, rfl⟩ hq
    have q₀h : q₀ ∈ half := (dilation_exp_mem_half _ _).1 hq
    obtain ⟨hwall, ePn⟩ := wallP n P hP
    have Pt : P.off = t := by rw [ePn]; rfl
    obtain ⟨-, hBP, hAP, -⟩ := flank_facts hJ hP
    have f₀ := flankAt₁ st.base st.simple n
    have uses : Uses P.X e (zoomEnd e (x₀.D₁ + P.off) (x₀.c n)) := by
      have h := f₀.ok
      rw [hP] at h
      exact h.1
    have eZ : cutOf J₁ .redraw n x₀.D₁ = P.X.gate e (x₀.D₁ + P.off) := by
      unfold cutOf
      rw [hP]
    set a := (x₀.c n).cutTo e (cutOf J₁ .redraw n x₀.D₁) with ha
    set d := x₀.D₁ + P.off + 10 * J₁.L with hd
    set sg := a.rev.firstTime (extendedLevel e d) with hsg
    have sg0 : 0 ≤ sg := N2_9.firstTime_nonneg _ _
    have sg1 : sg ≤ 1 := N2_9.firstTime_le_one _ _
    have gt : (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace = a.rev.run '' Icc 0 sg :=
      N15_1.trace_part a.rev le_rfl sg0 sg1
    rw [gt] at hq₀
    obtain ⟨v, hv, ev⟩ := hq₀
    have qa : q₀ ∈ a.trace := by
      have : a.rev.run v ∈ a.rev.trace := ⟨v, ⟨hv.1, hv.2.trans sg1⟩, rfl⟩
      rw [N14_1.trace_rev_eq] at this
      exact ev ▸ this
    have aways : a.trace ⊆ dilation (Real.exp (e.sign * (x₀.D₁ + P.off))) ''
        closure (⋃ b ∈ {b | Way P.X e b}, b.trace) := by
      rw [ha, eZ]
      exact tail_label hBP f₀.chord f₀.simple uses
    -- not deeper than the level
    have dq : e.sign * level q₀ ≤ d := by
      by_contra h
      have h := not_le.1 h
      have qn : q₀ ∈ e.near d := (mem_near_iff e d q₀h).2 h
      obtain ⟨w₀, hw₀, e₀⟩ : ∃ w ∈ vMid P.X.B, a.finish = dilation (Real.exp (e.sign * (x₀.D₁ + P.off))) w := by
        obtain ⟨-, -, -, -, -, ⟨w, hw, ew⟩, -⟩ :=
          label_beyond (D := x₀.D₁) (H := x₀.height₁ J₁ .redraw) hJ hP f₀.simple f₀.chord f₀.ok
        exact ⟨w, hw, ew.symm⟩
      have pre : IsPreconnected (a.rev.run '' Icc 0 v) :=
        isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono (Icc_subset_Icc le_rfl (hv.2.trans sg1)))
      have m := meets_level e pre (p := a.rev.run 0) (q := a.rev.run v) ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩
        ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩ (d := d) (d₁ := x₀.D₁ + P.off + J₁.L) (d₂ := d)
        (by rw [show a.rev.run 0 = a.finish from N1_1J.part_start a 1 0, e₀]
            exact vMid_shallow e hBP hAP (by linarith) hw₀)
        (ev.symm ▸ qn) (by linarith) le_rfl
      obtain ⟨p, ⟨w, hw, rfl⟩, pl⟩ := m
      have w01 : w ∈ unitInterval := ⟨hw.1, hw.2.trans (hv.2.trans sg1)⟩
      have sgw : sg ≤ w := firstLe w01 pl
      have wv : w = v := le_antisymm hw.2 (hv.2.trans sgw)
      rw [wv, ev] at pl
      have s2 : e.sign * e.sign = 1 := by cases e <;> simp [End.sign]
      exact level_not_near e pl (d := d) (d' := d) (by rw [← mul_assoc, s2, one_mul]) le_rfl qn
    have eq : dilation (Real.exp (e.sign * (D - x₀.D₁))) q₀ ∈ half := hq
    obtain ⟨y', hy', ey⟩ := aways qa
    refine ⟨⟨y', hy', ?_⟩, ?_⟩
    · rw [← ey, dil_add]
      congr 2
      rw [Pt]
      ring
    · rw [depth_dil e _ q₀h]
      rw [hd, Pt] at dq
      linarith
  have link_in : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      link P.X.B e (D + P.off)
        (dilation (Real.exp (e.sign * (D - x₀.D₁))) ((x₀.c n).cutTo e (cutOf J₁ .redraw n x₀.D₁)).finish)
        (cutPoint e (z.2.1 n)) ⊆ dilation (Real.exp (e.sign * (D + t))) '' vMid P.X.B := by
    intro n P hP
    obtain ⟨hwall, ePn⟩ := wallP n P hP
    have Pt : P.off = t := by rw [ePn]; rfl
    obtain ⟨-, hBP, -, -⟩ := flank_facts hJ hP
    have f₀ := flankAt₁ st.base st.simple n
    have f := flankAt₁ ok hs n
    rw [← Pt]
    refine link_sub hBP e _ ?_ ?_
    · obtain ⟨-, -, -, -, -, ⟨w, hw, ew⟩, -⟩ :=
        label_beyond (D := x₀.D₁) (H := x₀.height₁ J₁ .redraw) hJ hP f₀.simple f₀.chord f₀.ok
      refine ⟨w, hw, ?_⟩
      rw [← ew, dil_add]
      congr 2
      ring
    · obtain ⟨-, -, -, -, -, ⟨w, hw, ew⟩, -⟩ := label_beyond (D := x.D₁) (H := x.height₁ J₁ .redraw) hJ hP
        f.simple f.chord f.ok
      refine ⟨w, hw, ?_⟩
      rw [(cutPoint_trim st.ends st.allows₀ st.allows₁ ok hs n).2]
      exact ew
  have split : ∀ (n : Side) (q : Sph), q ∈ closing J₁ .redraw (x₀.c n) x₀.D₁ z.1.2 n (z.2.1 n) →
      ∃ P, J₁.flank .redraw n = some P ∧
        (q ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace ∨
          q ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) ''
            endRay e (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish ∨
          q ∈ dilation (Real.exp (e.sign * (D + t))) '' vMid P.X.B) := by
    intro n q hmem
    cases hP : J₁.flank .redraw n with
    | none =>
      unfold closing at hmem
      rw [hP] at hmem
      exact hmem.elim
    | some P =>
      have cl : closing J₁ .redraw (x₀.c n) x₀.D₁ z.1.2 n (z.2.1 n) =
          dilation (Real.exp (e.sign * (D - x₀.D₁))) '' ((farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace ∪
              endRay e (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish) ∪
            link P.X.B e (D + P.off)
              (dilation (Real.exp (e.sign * (D - x₀.D₁))) ((x₀.c n).cutTo e (cutOf J₁ .redraw n x₀.D₁)).finish)
              (cutPoint e (z.2.1 n)) := by
        unfold closing
        rw [hP]
        rfl
      rw [cl, image_union] at hmem
      refine ⟨P, rfl, ?_⟩
      rcases hmem with (h | h) | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (link_in n P hP h))]
  -- the end point of the far tail
  have finish_in : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      let f := dilation (Real.exp (e.sign * (D - x₀.D₁))) (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish
      f ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace ∧
        (f ∈ half → e.sign * level f = D + t + 10 * J₁.L) := by
    intro n P hP f
    have mem : (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish ∈ (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace :=
      ⟨1, unitInterval.one_mem, rfl⟩
    refine ⟨mem_image_of_mem _ mem, fun fh => ?_⟩
    have fh0 : (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish ∈ half := (dilation_exp_mem_half _ _).1 fh
    obtain ⟨hwall, ePn⟩ := wallP n P hP
    have Pt : P.off = t := by rw [ePn]; rfl
    obtain ⟨-, hBP, hAP, -⟩ := flank_facts hJ hP
    have f₀ := flankAt₁ st.base st.simple n
    have eZ : cutOf J₁ .redraw n x₀.D₁ = P.X.gate e (x₀.D₁ + P.off) := by
      unfold cutOf
      rw [hP]
    set a := (x₀.c n).cutTo e (cutOf J₁ .redraw n x₀.D₁) with ha
    set d := x₀.D₁ + P.off + 10 * J₁.L with hd
    obtain ⟨w₀, hw₀, e₀⟩ : ∃ w ∈ vMid P.X.B, a.finish = dilation (Real.exp (e.sign * (x₀.D₁ + P.off))) w := by
      obtain ⟨-, -, -, -, -, ⟨w, hw, ew⟩, -⟩ :=
        label_beyond (D := x₀.D₁) (H := x₀.height₁ J₁ .redraw) hJ hP f₀.simple f₀.chord f₀.ok
      exact ⟨w, hw, ew.symm⟩
    have wh : w₀ ∈ half := by
      obtain ⟨v, hv, rfl⟩ := hw₀
      exact hBP.2.2 ⟨v, hv.1, rfl⟩
    have afh : a.finish ∈ half := by
      rw [e₀]
      exact (dilation_exp_mem_half _ _).2 wh
    obtain ⟨c, sg, hsg, hc, hstart, hfin, -, ef⟩ := farTail_facts J₁ .redraw f₀.chord f₀.simple x₀.D₁ n P afh
    have fin : (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish = a.rev.run (a.rev.firstTime (extendedLevel e d)) :=
      N1_1J.part_finish _ _ _
    have closed : IsClosed (extendedLevel e d) := N14_1.isClosed_atLevel _
    have atr : a.trace = (e.outward (x₀.c n)).rev.run '' Icc ((e.outward (x₀.c n)).rev.firstTime
        (cutOf J₁ .redraw n x₀.D₁)) 1 := trace_cutTo_simple f₀.simple _ _
    have far : e.turn (pt 0) ∈ a.trace := by
      rw [atr]
      refine ⟨1, ⟨N2_9.firstTime_le_one _ _, le_rfl⟩, ?_⟩
      exact (rev_finish' _).trans (outward_ends e f₀.chord).1
    have m := meets_level e (C := a.trace) (by
        rw [atr]
        exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono
          (Icc_subset_Icc (N2_9.firstTime_nonneg _ _) le_rfl)))
      (p := a.finish) (q := e.turn (pt 0)) ⟨1, unitInterval.one_mem, rfl⟩ far (d := d)
      (d₁ := x₀.D₁ + P.off + J₁.L) (d₂ := x₀.D₁ + P.off + 20 * J₁.L)
      (by rw [e₀]; exact vMid_shallow e hBP hAP (by linarith) hw₀) (start_near e _) (by linarith) (by linarith)
    have onL : (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish ∈ extendedLevel e d := by
      rw [fin]
      refine run_firstTime_closed closed ?_
      rwa [N14_1.trace_rev_eq]
    change e.sign * level (dilation (Real.exp (e.sign * (D - x₀.D₁)))
      (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish) = _
    rw [depth_dil e _ fh0]
    have s2 : e.sign * e.sign = 1 := by cases e <;> simp [End.sign]
    have lv : e.sign * level (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish = d := by
      obtain ⟨w, -, -, dw⟩ := turn_coords e fh0
      have h1 : ¬ d < e.sign * level (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish := fun h =>
        level_not_near e onL (d := d) (d' := d) (by rw [← mul_assoc, s2, one_mul]) le_rfl ((mem_near_iff e d fh0).2 h)
      have h2 : ¬ e.sign * level (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish < d := by
        intro h
        set m := (e.sign * level (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish + d) / 2 with hm
        have := (mem_near_iff e m fh0).1 (level_near e (by linarith) onL)
        linarith
      exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [lv, hd, Pt]
    ring
  -- a point of the far ray
  have ray_in : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      ∀ q ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' endRay e (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish,
      q ∈ half → ∃ sg : ℝ, 0 < sg ∧ sg ≤ 1 ∧
        dilation (Real.exp (e.sign * (D - x₀.D₁))) (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish ∈ half ∧
        e.turn q = dilation sg (e.turn (dilation (Real.exp (e.sign * (D - x₀.D₁)))
          (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish)) := by
    rintro n P hP _ ⟨_, ⟨sg, rfl⟩, rfl⟩ hq
    set f := (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish with hf
    have key : e.turn (dilation (Real.exp (e.sign * (D - x₀.D₁))) (e.turn (dilation (sg : ℝ) (e.turn f)))) =
        dilation (sg : ℝ) (e.turn (dilation (Real.exp (e.sign * (D - x₀.D₁))) f)) := by
      rw [OffAProof.turn_dil, turnTurn, OffAProof.turn_dil]
      have comm : ∀ (a b : ℝ) (w : Sph), dilation a (dilation b w) = dilation b (dilation a w) := by
        intro a b w
        induction w using OnePoint.rec with
        | infty => rfl
        | coe v =>
          show ((((a : ℂ) * ((b : ℂ) * v) : ℂ)) : Sph) = ((((b : ℂ) * ((a : ℂ) * v) : ℂ)) : Sph)
          rw [mul_left_comm]
      exact comm _ _ _
    have h2 : e.turn (dilation (Real.exp (e.sign * (D - x₀.D₁))) (e.turn (dilation (sg : ℝ) (e.turn f)))) ∈ half :=
      OffAProof.turn_mem_half e hq
    rw [key] at h2
    have sgpos : 0 < (sg : ℝ) := by
      refine lt_of_le_of_ne sg.2.1 fun h => ?_
      rw [← h] at h2
      exact dil_zero_not_half _ h2
    have h3 : e.turn (dilation (Real.exp (e.sign * (D - x₀.D₁))) f) ∈ half := by
      rw [← Real.exp_log sgpos] at h2
      exact (dilation_exp_mem_half _ _).1 h2
    have h4 := OffAProof.turn_mem_half e h3
    rw [turnTurn] at h4
    exact ⟨sg, sgpos, sg.2.2, h4, key⟩
  have ray_dep : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P →
      ∀ q ∈ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' endRay e (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish,
      q ∈ half → e.sign * level q ≤ D + t + 10 * J₁.L → q = dilation (Real.exp (e.sign * (D - x₀.D₁)))
        (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish := by
    intro n P hP q hmem hq dq
    obtain ⟨sg, sg0, sg1, fh, eq⟩ := ray_in n P hP q hmem hq
    have fd := (finish_in n P hP).2 fh
    set f := dilation (Real.exp (e.sign * (D - x₀.D₁))) (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish with hf
    obtain ⟨w, hw, ew, dw⟩ := turn_coords e fh
    have etf : e.turn f = pt w := by rw [ew, turnTurn]
    have eq' : e.turn q = pt ((sg : ℂ) * w) := by
      rw [eq, etf]
      rfl
    have imq : 0 < ((sg : ℂ) * w).im := by
      rw [Complex.im_ofReal_mul]
      exact mul_pos sg0 hw
    have eqq : q = e.turn (pt ((sg : ℂ) * w)) := by rw [← eq', turnTurn]
    have w0 : 0 < ‖w‖ := by
      refine norm_pos_iff.2 fun h => ?_
      rw [h] at hw
      exact lt_irrefl (0 : ℝ) hw
    have dqq : e.sign * level q = -Real.log sg + e.sign * level f := by
      rw [eqq, depth_turn e imq, dw, norm_mul, Complex.norm_real, Real.norm_of_nonneg sg0.le,
        Real.log_mul sg0.ne' w0.ne']
      ring
    have : 0 ≤ Real.log sg := by linarith
    have s1 : sg = 1 := by
      refine le_antisymm sg1 ?_
      by_contra h
      exact absurd (Real.log_neg sg0 (not_le.1 h)) (not_lt.2 this)
    rw [eqq, s1, Complex.ofReal_one, one_mul, ← ew]
  -- the middle box, the piece of the crossing and the level ray miss the tail
  have tail_box : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P → ∀ w ∈ B.area,
      u w ∉ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace := by
    intro n P hP w hw hmem
    have uh : u w ∈ half := (uhalf w).2 (hBhalf hw)
    obtain ⟨⟨y', hy', ey⟩, -⟩ := tail_in n P hP _ hmem uh
    obtain ⟨hwall, ePn⟩ := wallP n P hP
    subst ePn
    have apart := (hJ.models.apart J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall).1.right
    have same : dilation (Real.exp (e.sign * off)) w = dilation (Real.exp (e.sign * t)) y' := by
      have h := congrArg (dilation (Real.exp (-(e.sign * D)))) ey
      rw [hu, dil_add, dil_add] at h
      convert h using 3
      · rw [hH]; ring
      · ring_nf
    have inbox : dilation (Real.exp (e.sign * off)) w ∈ boxAt e ((J₁.a : ℝ) * J₁.L) (J₁.A.mid J₁.i).B :=
      ⟨w, eBm ▸ hw, rfl⟩
    have inc : dilation (Real.exp (e.sign * t)) y' ∈ closure (tubeAt e t (J₁.A.edge J₁.h n).broad) := by
      rw [tubeAt_eq]
      refine image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _))
        ⟨y', closure_mono (iUnion₂_subset fun a ha => ?_) hy', rfl⟩
      exact follows_sub _ ha.2.2.2.1
    exact disjoint_left.1 apart inbox (same ▸ inc)
  have tail_run : ∀ (n : Side) (P : Piece), J₁.flank .redraw n = some P → ∀ v ∈ Icc 0 τ,
      u (r.run v) ∉ dilation (Real.exp (e.sign * (D - x₀.D₁))) '' (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).trace := by
    intro n P hP v hv hmem
    have uh : u (r.run v) ∈ half := (uhalf _).2 (rhalf v hv)
    obtain ⟨⟨y', hy', ey⟩, dq⟩ := tail_in n P hP _ hmem uh
    obtain ⟨hwall, ePn⟩ := wallP n P hP
    subst ePn
    have same : dilation (Real.exp (e.sign * off)) (r.run v) = dilation (Real.exp (e.sign * t)) y' := by
      have h := congrArg (dilation (Real.exp (-(e.sign * D)))) ey
      rw [hu, dil_add, dil_add] at h
      convert h using 3
      · rw [hH]; ring
      · ring_nf
    set p := dilation (Real.exp (e.sign * off)) (r.run v) with hp
    have pd : e.sign * level p = e.sign * level (r.run v) + off := depth_dil e _ (rhalf v hv)
    have udq := udep _ (rhalf v hv)
    have y'h : y' ∈ half :=
      (dilation_exp_mem_half (e.sign * t) y').1 (same ▸ (dilation_exp_mem_half _ _).2 (rhalf v hv))
    have y'd : e.sign * level p = e.sign * level y' + t := by
      rw [same]
      exact depth_dil e _ y'h
    have thr : Through (J₁.A.edge J₁.h n).broad e J₁.L 12 := hJ.models.edgeThrough J₁.h n hwall
    -- the point of the tail is on a patch of the shield before the last
    have early : y' ∈ closure (⋃ l ∈ {l | l + 1 < (J₁.A.edge J₁.h n).broad.n}, (J₁.A.edge J₁.h n).broad.patch l) := by
      have sub : (⋃ a ∈ {a | Way (J₁.edgePiece n).X e a}, a.trace) ⊆
          (⋃ l ∈ {l | l + 1 < (J₁.A.edge J₁.h n).broad.n}, (J₁.A.edge J₁.h n).broad.patch l) ∪ e.near (11 * J₁.L) := by
        refine iUnion₂_subset fun a ha q hq => ?_
        have ha4 : (J₁.A.edge J₁.h n).broad.follows a := ha.2.2.2.1
        obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.1 (follows_sub _ ha4 hq)
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h | h
        · exact Or.inl (mem_iUnion₂.2 ⟨k, h, hqk⟩)
        refine Or.inr ?_
        have ek : (J₁.A.edge J₁.h n).broad.n - 1 = k := by omega
        have last := thr.ends.2.2.1 ⟨ek.symm ▸ hqk, ha.1 hq⟩
        have c : ((12 : ℝ) - 1) * J₁.L = 11 * J₁.L := by norm_num
        push_cast at last
        rwa [c] at last
      have h := closure_mono sub hy'
      rw [closure_union] at h
      rcases h with h | h
      · exact h
      exfalso
      have := (mem_near_iff e _ y'h).1 (closureNear e (d' := 10 * J₁.L + J₁.L / 2) (by linarith) h)
      linarith
    have fin : {l | l + 1 < (J₁.A.edge J₁.h n).broad.n}.Finite :=
      (finite_Iio (J₁.A.edge J₁.h n).broad.n).subset fun l (hl : l + 1 < _) => mem_Iio.2 (by omega)
    rw [fin.closure_biUnion] at early
    obtain ⟨l, hl, yl⟩ := mem_iUnion₂.1 early
    obtain ⟨k, hk, rk⟩ := rpatch v hv
    have cl := (hJ.models.clear J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall).2.1 k l hk hl
    have m1 : p ∈ closure (patchAt e off (J₁.A.mid J₁.i).longer k) \ e.near (t + 11 * J₁.L) := by
      refine ⟨subset_closure ⟨_, rk, rfl⟩, fun h => ?_⟩
      have := (mem_near_iff e _ ((dilation_exp_mem_half _ _).2 (rhalf v hv))).1 h
      change t + 11 * J₁.L < e.sign * level p at this
      have := rup v hv
      linarith
    refine disjoint_left.1 cl m1 ?_
    rw [same]
    exact image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _)) ⟨y', yl, rfl⟩
  -- the three parts of the path
  have box_out : ∀ w ∈ B.area, Q (u w) := by
    intro w hw
    have uh : u w ∈ half := (uhalf w).2 (hBhalf hw)
    have du := udep w (hBhalf hw)
    have bw := boxdep w hw
    have deep : D + off - 4 * J₁.L < e.sign * level (u w) := by rw [du, hH]; linarith
    refine ⟨uh, fun h => ?_⟩
    obtain ⟨n, h⟩ := mem_iUnion.1 h
    change u w ∈ (z.2.1 n).trace ∪ closing J₀ .redraw (x₀.c n) x₀.D₀ z.1.1 n (z.2.1 n) ∪
      closing J₁ .redraw (x₀.c n) x₀.D₁ z.1.2 n (z.2.1 n) at h
    rcases h with (h | h) | h
    · obtain ⟨c1, -, c3⟩ := flank_case _ uh deep n h
      cases hP : J₁.flank .redraw n with
      | none => exact c3 hP
      | some P =>
        obtain ⟨m, hm, k⟩ := c1 P hP
        obtain ⟨hwall, ePn⟩ := wallP n P hP
        subst ePn
        have mixed := (hJ.central.mixed J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall x₁ hx₁' m hm).2.2.2.2.2
        refine disjoint_left.1 mixed k ⟨w, eBm ▸ hw, ?_⟩
        rw [hu, dil_add]
        congr 2
        change e.sign * ((J₁.a : ℝ) * J₁.L - ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L) = -(e.sign * (D + t)) + e.sign * H
        rw [hH, offa, ht]
        ring
    · exact common _ uh (by linarith) n h
    · obtain ⟨P, hP, h | h | h⟩ := split n _ h
      · exact tail_box n P hP w hw h
      · have le : e.sign * level (u w) ≤ D + t + 10 * J₁.L := by rw [du, hH]; linarith
        have eq := ray_dep n P hP _ h uh le
        exact tail_box n P hP w hw (eq ▸ (finish_in n P hP).1)
      · obtain ⟨hwall, ePn⟩ := wallP n P hP
        subst ePn
        have apart := (hJ.models.apart J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall).1.boxes
        obtain ⟨v, hv, ev⟩ := h
        have va : v ∈ (J₁.A.edge J₁.h n).B.area := by
          obtain ⟨a, ha, rfl⟩ := hv
          exact ⟨a, ha.1, rfl⟩
        have same : dilation (Real.exp (e.sign * t)) v = dilation (Real.exp (e.sign * off)) w := by
          have h := congrArg (dilation (Real.exp (-(e.sign * D)))) ev
          rw [hu, dil_add, dil_add] at h
          convert h using 3
          · ring_nf
          · rw [hH]; ring
        have inbox : dilation (Real.exp (e.sign * off)) w ∈ boxAt e ((J₁.a : ℝ) * J₁.L) (J₁.A.mid J₁.i).B :=
          ⟨w, eBm ▸ hw, rfl⟩
        exact disjoint_left.1 apart inbox ⟨v, va, same⟩
  have run_out : ∀ v ∈ Icc 0 τ, Q (u (r.run v)) := by
    intro v hv
    have uh : u (r.run v) ∈ half := (uhalf _).2 (rhalf v hv)
    have du := udep _ (rhalf v hv)
    have lo := rlow v hv
    have hi := rup v hv
    have deep : D + off - 4 * J₁.L < e.sign * level (u (r.run v)) := by rw [du, hH]; linarith
    refine ⟨uh, fun h => ?_⟩
    obtain ⟨n, h⟩ := mem_iUnion.1 h
    change u (r.run v) ∈ (z.2.1 n).trace ∪ closing J₀ .redraw (x₀.c n) x₀.D₀ z.1.1 n (z.2.1 n) ∪
      closing J₁ .redraw (x₀.c n) x₀.D₁ z.1.2 n (z.2.1 n) at h
    rcases h with (h | h) | h
    · obtain ⟨c1, -, c3⟩ := flank_case _ uh deep n h
      cases hP : J₁.flank .redraw n with
      | none => exact c3 hP
      | some P =>
        obtain ⟨m, hm, k⟩ := c1 P hP
        obtain ⟨hwall, ePn⟩ := wallP n P hP
        subst ePn
        have mixed := (hJ.central.mixed J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall x₁ hx₁' m hm).2.2.2.1
        obtain ⟨j, hj, rj⟩ := rpatch v hv
        refine disjoint_left.1 (mixed j (Nat.zero_le _) hj) (subset_closure ⟨_, rj, ?_⟩) k
        rw [hu, dil_add]
        congr 2
        change e.sign * ((J₁.a : ℝ) * J₁.L - ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L) = -(e.sign * (D + t)) + e.sign * H
        rw [hH, offa, ht]
        ring
    · exact common _ uh (by linarith) n h
    · obtain ⟨P, hP, h | h | h⟩ := split n _ h
      · exact tail_run n P hP v hv h
      · have le : e.sign * level (u (r.run v)) ≤ D + t + 10 * J₁.L := by rw [du, hH]; linarith
        have eq := ray_dep n P hP _ h uh le
        exact tail_run n P hP v hv (eq ▸ (finish_in n P hP).1)
      · obtain ⟨hwall, ePn⟩ := wallP n P hP
        subst ePn
        have apart := (hJ.models.apart J₁.i J₁.h J₁.j J₁.a J₁.b hJ.fits n hwall).1.left
        obtain ⟨y', hy', ev⟩ := h
        have va : y' ∈ (J₁.A.edge J₁.h n).B.area := by
          obtain ⟨a, ha, rfl⟩ := hy'
          exact ⟨a, ha.1, rfl⟩
        have same : dilation (Real.exp (e.sign * t)) y' = dilation (Real.exp (e.sign * off)) (r.run v) := by
          have h := congrArg (dilation (Real.exp (-(e.sign * D)))) ev
          rw [hu, dil_add, dil_add] at h
          convert h using 3
          · ring_nf
          · rw [hH]; ring
        have intube : dilation (Real.exp (e.sign * off)) (r.run v) ∈
            closure (tubeAt e ((J₁.a : ℝ) * J₁.L) (J₁.A.mid J₁.i).broad) := by
          rw [tubeAt_eq]
          exact subset_closure ⟨_, follows_sub _ rbroad (rsub v hv), rfl⟩
        exact disjoint_left.1 apart intube ⟨y', va, same⟩
  have ray_out : ∀ ρ ∈ Ioc 0 ρ₁, Q (ray ρ) := by
    intro ρ hρ'
    rcases eq_or_lt_of_le hρ'.2 with h | h
    · rw [h, eray]
      exact run_out τ τmem
    have qh := rayhalf ρ hρ'.1
    have deep := raydeep ρ hρ'.1 h
    have deep' : D + off - 4 * J₁.L < e.sign * level (ray ρ) := by linarith
    refine ⟨qh, fun hmem => ?_⟩
    obtain ⟨n, hmem⟩ := mem_iUnion.1 hmem
    change ray ρ ∈ (z.2.1 n).trace ∪ closing J₀ .redraw (x₀.c n) x₀.D₀ z.1.1 n (z.2.1 n) ∪
      closing J₁ .redraw (x₀.c n) x₀.D₁ z.1.2 n (z.2.1 n) at hmem
    rcases hmem with (hmem | hmem) | hmem
    · obtain ⟨-, c2, c3⟩ := flank_case _ qh deep' n hmem
      cases hP : J₁.flank .redraw n with
      | none => exact c3 hP
      | some P =>
        have := c2 P hP
        linarith
    · exact common _ qh (by linarith) n hmem
    · obtain ⟨P, hP, hm | hm | hm⟩ := split n _ hmem
      · have := (tail_in n P hP _ hm qh).2
        linarith
      · obtain ⟨sg, sg0, -, fh, eq⟩ := ray_in n P hP _ hm qh
        have ftail := (finish_in n P hP).1
        have fd := (finish_in n P hP).2 fh
        set f := dilation (Real.exp (e.sign * (D - x₀.D₁))) (farTail J₁ .redraw (x₀.c n) x₀.D₁ n P).finish with hf
        obtain ⟨w, hw, ew, dw⟩ := turn_coords e fh
        have etf : e.turn f = pt w := by rw [ew, turnTurn]
        have eray' : e.turn (ray ρ) = pt ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
          simp only [hray]
          rw [turnTurn]
        rw [eray', etf] at eq
        have eq' : (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = (sg : ℂ) * w := OnePoint.coe_injective eq
        have nw : ‖w‖ = ρ₁ := by
          have h1 : Real.log ‖w‖ = Real.log ρ₁ := by
            have h2 := dζ
            rw [dτ] at h2
            rw [fd] at dw
            linarith
          have w0 : 0 < ‖w‖ := by
            refine norm_pos_iff.2 fun h => ?_
            rw [h] at hw
            exact lt_irrefl (0 : ℝ) hw
          exact Real.log_injOn_pos w0 ρpos h1
        have ρsg : ρ = sg * ρ₁ := by
          have h1 := congrArg norm eq'
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hρ'.1.le, Real.norm_of_nonneg sg0.le, nw] at h1
          exact h1
        have wζ : w = ζ := by
          have h1 : ((ρ₁ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = ζ := by
            rw [hρ₁, hφ, Complex.norm_mul_exp_arg_mul_I]
          have sgne : ((sg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sg0.ne'
          refine mul_left_cancel₀ sgne ?_
          rw [← eq', ← h1, ρsg]
          push_cast
          ring
        have : f = u (r.run τ) := by rw [ew, wζ, ← eζ]
        exact tail_run n P hP τ τmem (this ▸ ftail)
      · obtain ⟨hwall, ePn⟩ := wallP n P hP
        obtain ⟨-, hBP, hAP, -⟩ := flank_facts hJ hP
        have Pt : P.off = t := by rw [ePn]; rfl
        obtain ⟨v, hv, ev⟩ := hm
        have va : v ∈ P.X.B.area := by
          obtain ⟨a, ha, rfl⟩ := hv
          exact ⟨a, ha.1, rfl⟩
        have vd := (depth_box e hBP hAP va).2
        have := depth_dil e (D + t) (hBP.2.2 va)
        rw [ev] at this
        linarith
  -- the path, moved to the coordinates of the other end
  set K : Set Sph := u '' B.area ∪ u '' (r.run '' Icc 0 τ) ∪ ray '' Ioc 0 ρ₁ with hK
  have frameConv : Convex ℝ EndBox.frame := by
    have e : EndBox.frame = Complex.reLm ⁻¹' Icc (-4) 5 ∩ Complex.imLm ⁻¹' Icc (-4) 4 := by
      ext w
      simp only [EndBox.frame, mem_setOf_eq, abs_le, mem_inter_iff, mem_preimage, mem_Icc,
        Complex.reLm_coe, Complex.imLm_coe]
    rw [e]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have rcont : Continuous ray := by
    refine (turnCont e).comp (OnePoint.continuous_coe.comp ?_)
    fun_prop
  have startA : u x'.start ∈ u '' B.area := mem_image_of_mem u hstart
  have Kconn : IsPreconnected K := by
    have c1 : IsPreconnected (u '' B.area) :=
      (frameConv.isPreconnected.image _ hB.1).image _ ucont.continuousOn
    have c2 : IsPreconnected (u '' (r.run '' Icc 0 τ)) :=
      (isPreconnected_Icc.image _ ((N1_2.continuousOn_run r).mono (Icc_subset_Icc le_rfl τle))).image _
        ucont.continuousOn
    have c3 : IsPreconnected (ray '' Ioc 0 ρ₁) := isPreconnected_Ioc.image _ rcont.continuousOn
    refine IsPreconnected.union (u (r.run τ)) (Or.inr (mem_image_of_mem u (mem_image_of_mem _ τmem)))
      ⟨ρ₁, ⟨ρpos, le_rfl⟩, eray⟩ ?_ c3
    exact IsPreconnected.union (u x'.start) startA
      (mem_image_of_mem u ⟨0, ⟨le_rfl, τ0⟩, rstart⟩) c1 c2
  have KQ : ∀ q ∈ K, Q q := by
    rintro q ((⟨w, hw, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩) | ⟨ρ, hρ', rfl⟩)
    exacts [box_out w hw, run_out v hv, ray_out ρ hρ']
  set V : Set Sph := (halfᶜ ∪ ⋃ n, seenFlank J₀ J₁ x₀ z n)ᶜ with hV
  have gV : g '' K ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩ (h | h)
    · exact h ((ghalf q).2 (KQ q hq).1)
    · obtain ⟨n, p, hp, ep⟩ := mem_iUnion.1 h
      exact (KQ q hq).2 (mem_iUnion.2 ⟨n, ginj ep ▸ hp⟩)
  have h1B : B.F 1 ∈ B.area := by
    refine ⟨1, ?_, rfl⟩
    refine ⟨?_, ?_⟩ <;> norm_num
  have base : pt (midBasePoint J₁ .redraw) = B.F 1 := by
    obtain ⟨w, -, hw⟩ := hBhalf h1B
    have : midBasePoint J₁ .redraw = w := by
      change value (B.F 1) = w
      rw [← hw]
      rfl
    rw [this]
    exact hw
  have ebare : bare J₀ J₁ x₀ z = connectedComponentIn V (pt (midBasePoint J₁ .redraw)) := rfl
  have baseK : pt (midBasePoint J₁ .redraw) ∈ g '' K := by
    rw [base]
    exact ⟨u (B.F 1), Or.inl (Or.inl (mem_image_of_mem u h1B)), gu _⟩
  have inbare : g '' K ⊆ bare J₀ J₁ x₀ z := by
    rw [ebare]
    exact (Kconn.image _ gcont.continuousOn).subset_connectedComponentIn baseK gV
  have lim : e.turn (pt 0) ∈ closure K := by
    have h0 : ray 0 = e.turn (pt 0) := by
      simp only [hray, Complex.ofReal_zero, zero_mul]
    have m : (0 : ℝ) ∈ closure (Ioc 0 ρ₁) := by
      rw [closure_Ioc ρpos.ne]
      exact left_mem_Icc.2 ρpos.le
    rw [← h0]
    exact closure_mono subset_union_right (image_closure_subset_closure_image rcont (mem_image_of_mem ray m))
  have := image_closure_subset_closure_image gcont (mem_image_of_mem g lim)
  rw [show g (e.turn (pt 0)) = e.turn (pt 0) from turnZeroFix _ _] at this
  exact closure_mono inbare this

end Choice

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.Choice.atOther_of
