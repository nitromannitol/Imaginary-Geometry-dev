import IGBlueprint.Lib.N77_4Swap
import IGBlueprint.Lib.N77_4Match
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N77_4Narrow
import Mathlib.Analysis.Complex.CoveringMap

/-!
Exchanging one of the ordered lifts for node 77.4.

Only the set of points of a lift matters: a line may replace the middle one of three ordered lines as soon as its
points lie on the old one or in a connected set which misses the two outer ones and meets the old one. The second
lemma gives the set of points of every lift of a path from a logarithm of the path.
-/

noncomputable section

open Set Filter Topology Complex
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_4Swap

namespace IGBlueprint.Lib.N77_4Exchange

/-- Replace the middle one of three ordered lines. -/
theorem swap_lower {p q q' r : Passage} (hp : p.line) (hq : q.line) (hq' : q'.line) (hr : r.line)
    (l1 : Low p q) (l2 : Low q r) (n1 : ¬ p.sharedAny q) (n2 : ¬ q.sharedAny r) (W : Set ℂ)
    (hW : IsPreconnected W) (dp : Disjoint W (range p.pos)) (dr : Disjoint W (range r.pos))
    (meet : (W ∩ range q.pos).Nonempty) (sub : range q'.pos ⊆ range q.pos ∪ W) :
    Low p q' ∧ Low q' r ∧ ¬ p.sharedAny q' ∧ ¬ q'.sharedAny r := by
  have P := properLine_of_line hp
  have Q := properLine_of_line hq
  have Q' := properLine_of_line hq'
  have R := properLine_of_line hr
  have closure_up : closure (upSet p.pos) ⊆ upSet p.pos ∪ range p.pos := by
    obtain ⟨-, hD, hUD, hcov, -⟩ := P.sides
    intro z hz
    by_contra hc
    have hzD : z ∈ downSet p.pos := by
      have : z ∈ upSet p.pos ∪ downSet p.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_left fun h => hc (Or.inl h)
    exact (hUD.closure_left hD).le_bot ⟨hz, hzD⟩
  have closure_down : closure (downSet r.pos) ⊆ downSet r.pos ∪ range r.pos := by
    obtain ⟨hU, -, hUD, hcov, -⟩ := R.sides
    intro z hz
    by_contra hc
    have hzU : z ∈ upSet r.pos := by
      have : z ∈ upSet r.pos ∪ downSet r.pos := by
        rw [hcov]; exact fun h => hc (Or.inr h)
      exact this.resolve_right fun h => hc (Or.inl h)
    exact (hUD.symm.closure_left hU).le_bot ⟨hz, hzU⟩
  have qp : range q.pos ⊆ upSet p.pos ∪ range p.pos := l1.2.2.2.trans closure_up
  have qr : range q.pos ⊆ downSet r.pos ∪ range r.pos := l2.2.2.1.trans closure_down
  obtain ⟨z, zW, zq⟩ := meet
  have Wp : W ⊆ upSet p.pos := by
    obtain ⟨hU, hD, hUD, hcov, -⟩ := P.sides
    refine hW.subset_left_of_subset_union hU hD hUD (fun w hw => ?_) ⟨z, zW, ?_⟩
    · rw [hcov]; exact disjoint_left.1 dp hw
    · exact (qp zq).resolve_right (disjoint_left.1 dp zW)
  have Wr : W ⊆ downSet r.pos := by
    obtain ⟨hU, hD, hUD, hcov, -⟩ := R.sides
    refine hW.subset_left_of_subset_union hD hU hUD.symm (fun w hw => ?_) ⟨z, zW, ?_⟩
    · rw [union_comm, hcov]; exact disjoint_left.1 dr hw
    · exact (qr zq).resolve_right (disjoint_left.1 dr zW)
  have u1 : range q'.pos ⊆ upSet p.pos ∪ range p.pos :=
    sub.trans (union_subset qp (Wp.trans subset_union_left))
  have u2 : range q'.pos ⊆ downSet r.pos ∪ range r.pos :=
    sub.trans (union_subset qr (Wr.trans subset_union_left))
  have S1 := sides_of_right P Q' u1
  have S2 := sides_of_left Q' R u2
  have N1 := noRun_of_no_sharedAny P Q hp.1 hq.1 n1
  have N2 := noRun_of_no_sharedAny Q R hq.1 hr.1 n2
  refine ⟨⟨S1.1, S1.2.1, S1.2.2.1, S1.2.2.2⟩, ⟨S2.1, S2.2.1, S2.2.2.1, S2.2.2.2⟩, ?_, ?_⟩
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    refine N1 x y hxy ?_
    rintro w hw
    have h1 := arc_of_piece_eq P Q' hxy he hw
    have h2 : w ∈ range p.pos := image_subset_range _ _ hw
    exact (sub h1).resolve_right fun h => disjoint_left.1 dp h h2
  · rintro ⟨x, -, y, -, x', -, y', -, hxy, hxy', he⟩
    have h1 := arc_of_piece_eq Q' R hxy he
    have h2 : ∀ u ∈ Icc x y, q'.pos u ∈ range q.pos := fun u hu =>
      (sub (mem_range_self u)).resolve_right fun h =>
        disjoint_left.1 dr h (h1 (mem_image_of_mem _ hu))
    obtain ⟨a, b, hab, e⟩ := arc_transfer Q' Q hxy h2
    exact N2 a b hab (e ▸ h1)

/-- The partition property of the three lines from their order. -/
theorem partition {a b c : Passage} (ha : a.line) (hb : b.line) (hc : c.line) (e : c.pos = deck 1 ∘ a.pos)
    (l1 : Low a b) (l2 : Low b c) (n1 : ¬ a.sharedAny b) (n2 : ¬ b.sharedAny c) : logPartition a b c := by
  have A := properLine_of_line ha
  have B := properLine_of_line hb
  have C := properLine_of_line hc
  have N1 := noRun_of_no_sharedAny A B ha.1 hb.1 n1
  have N2 := noRun_of_no_sharedAny B C hb.1 hc.1 n2
  refine logPartition_of A B e ⟨l1.1, l1.2.1⟩ ⟨l2.1, l2.2.1⟩ (fun x y x' y' hxy _ he => ?_)
    (fun x y x' y' hxy hxy' he => ?_)
  · exact N1 x y hxy (he ▸ image_subset_range _ _)
  · exact N2 x' y' hxy' (he ▸ image_subset_range _ _)

/-- A nonvanishing function on a simply connected space has a continuous logarithm. -/
theorem exists_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ l : A → ℂ, Continuous l ∧ ∀ a, Complex.exp (l a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let g : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a, h0 a⟩, hf.subtype_mk h0⟩
  have he : (⟨_, (Complex.log (f a₀)).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = g a₀ :=
    Subtype.ext (Complex.exp_log (h0 a₀))
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ (Complex.log (f a₀)) he
  exact ⟨F, F.continuous, fun a => congrArg Subtype.val (congrFun hF a)⟩

/-- Two continuous logarithms on a preconnected space differ by a whole number of turns. -/
theorem log_diff {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (f g : A → ℂ) (cf : Continuous f)
    (cg : Continuous g) (h : ∀ a, Complex.exp (f a) = Complex.exp (g a)) : ∃ k : ℤ, ∀ a, f a = deck k (g a) := by
  rcases isEmpty_or_nonempty A with e | ⟨⟨a₀⟩⟩
  · exact ⟨0, fun a => (e.false a).elim⟩
  have cδ : Continuous fun a => f a - g a := cf.sub cg
  have eδ : ∀ a, Complex.exp (f a - g a) = 1 := fun a => by
    rw [Complex.exp_sub, h a, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (eδ a₀)
  refine ⟨k, fun a => ?_⟩
  have h1 : f a - g a = f a₀ - g a₀ :=
    congrFun (isCoveringMap_exp.eq_of_comp_eq cδ (continuous_const (y := f a₀ - g a₀))
      (funext fun x => Subtype.ext (show Complex.exp (f x - g x) = Complex.exp (f a₀ - g a₀) by rw [eδ x, eδ a₀])) a₀ rfl) a
  rw [hk, sub_eq_iff_eq_add] at h1
  rw [h1]
  unfold deck fullTurn
  push_cast
  ring

private theorem pt_exp_ne0 (z : ℂ) : pt (Complex.exp z) ≠ pt 0 := fun h =>
  Complex.exp_ne_zero z (OnePoint.coe_injective h)

private theorem pt_exp_nep (z : ℂ) : pt (Complex.exp z) ≠ pole := OnePoint.coe_ne_infty _

/-- The points of a logarithm of a path are those of a logarithm of its canonical parametrization. -/
theorem log_range {F : ℝ → Sph} {l lR : ℝ → ℂ} (cF : ContinuousOn F unitInterval) (F0 : F 0 = pt 0)
    (F1 : F 1 = pole) (cl : ContinuousOn l (Ioo 0 1)) (hl : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (l t)) = F t)
    (clR : ContinuousOn lR (Ioo 0 1))
    (hR : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (lR t)) = (Curve.ofFun F).run t) :
    (∃ k : ℤ, l '' Ioo 0 1 = deck k '' (lR '' Ioo 0 1)) ∧ (InjOn l (Ioo 0 1) → InjOn lR (Ioo 0 1)) := by
  have sI : Ioo (0 : ℝ) 1 ⊆ unitInterval := Ioo_subset_Icc_self
  obtain ⟨q, hq, eq⟩ : ∃ q : RawCurve, (∀ u : unitInterval, q u = F u) ∧ Curve.ofFun F = Curve.ofRaw q :=
    ⟨⟨fun u => F u, cF.domRestrict⟩, fun _ => rfl, IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl⟩
  have hL := IGBlueprint.Lib.N15_1.clock_pos_of (p := q) (by
    rw [show q 0 = F 0 from hq 0, show q 1 = F 1 from hq 1, F0, F1]
    exact OnePoint.coe_ne_infty _)
  have run : ∀ t : unitInterval, (Curve.ofFun F).run (IGBlueprint.Lib.N4_3Rep.Phi q t) = F t := by
    intro t
    rw [eq, IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL t, hq]
  have s0 : (Curve.ofFun F).run 0 = pt 0 := by
    have := run 0
    rw [IGBlueprint.Lib.N4_3Rep.Phi_zero q hL] at this
    exact this.trans F0
  have s1 : (Curve.ofFun F).run 1 = pole := by
    have := run 1
    rw [IGBlueprint.Lib.N4_3Rep.Phi_one q hL] at this
    exact this.trans F1
  set φ : ℝ → ℝ := fun t => (IGBlueprint.Lib.N4_3Rep.Phi q (projIcc 0 1 zero_le_one t) : ℝ) with hφ
  have cφ : Continuous φ := continuous_subtype_val.comp
    ((IGBlueprint.Lib.N4_3Rep.Phi_continuous q).comp continuous_projIcc)
  have run' : ∀ t ∈ Ioo (0 : ℝ) 1, (Curve.ofFun F).run (φ t) = F t := by
    intro t ht
    simp only [hφ, projIcc_of_mem zero_le_one (sI ht)]
    exact run ⟨t, sI ht⟩
  have into : MapsTo φ (Ioo 0 1) (Ioo 0 1) := by
    intro t ht
    have r := (run' t ht).trans (hl t ht).symm
    have m : φ t ∈ unitInterval := Subtype.prop _
    refine ⟨lt_of_le_of_ne m.1 fun h => ?_, lt_of_le_of_ne m.2 fun h => ?_⟩
    · rw [← h, s0] at r
      exact pt_exp_ne0 _ r.symm
    · rw [h, s1] at r
      exact pt_exp_nep _ r.symm
  have surj : SurjOn φ (Ioo 0 1) (Ioo 0 1) := by
    intro y hy
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨y, sI hy⟩
    have e : φ x = y := by
      simp only [hφ, projIcc_of_mem zero_le_one x.2, Subtype.coe_eta, hx]
    refine ⟨x, ⟨lt_of_le_of_ne x.2.1 fun h => ?_, lt_of_le_of_ne x.2.2 fun h => ?_⟩, e⟩
    · have : x = 0 := Subtype.ext h.symm
      rw [this, IGBlueprint.Lib.N4_3Rep.Phi_zero q hL] at hx
      exact hy.1.ne (congrArg Subtype.val hx)
    · have : x = 1 := Subtype.ext h
      rw [this, IGBlueprint.Lib.N4_3Rep.Phi_one q hL] at hx
      exact hy.2.ne' (congrArg Subtype.val hx)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨k, hk⟩ := log_diff (A := Ioo (0 : ℝ) 1) (fun t => l t) (fun t => lR (φ t))
    (continuousOn_iff_continuous_restrict.1 cl)
    (clR.comp_continuous (cφ.comp continuous_subtype_val) fun t => into t.2)
    (fun t => OnePoint.coe_injective (show pt (Complex.exp (l t)) = pt (Complex.exp (lR (φ t))) by
      rw [hl t t.2, hR _ (into t.2), run' t t.2]))
  refine ⟨⟨k, ?_⟩, fun il y hy y' hy' e => ?_⟩
  swap
  · obtain ⟨t, ht, rfl⟩ := surj hy
    obtain ⟨t', ht', rfl⟩ := surj hy'
    have : l t = l t' := (hk ⟨t, ht⟩).trans ((congrArg (deck k) e).trans (hk ⟨t', ht'⟩).symm)
    rw [il ht ht' this]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨φ t, into ht, rfl⟩, (hk ⟨t, ht⟩).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨t, ht, e⟩ := surj hy
    exact ⟨t, ht, by rw [← e]; exact hk ⟨t, ht⟩⟩

/-- The canonical parametrization of a path has a logarithm if the path has one. -/
theorem run_log {F : ℝ → Sph} {l : ℝ → ℂ} (cF : ContinuousOn F unitInterval) (F0 : F 0 = pt 0)
    (F1 : F 1 = pole) (hl : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (l t)) = F t) :
    ∃ lR : ℝ → ℂ, ContinuousOn lR (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (lR t)) = (Curve.ofFun F).run t := by
  have sI : Ioo (0 : ℝ) 1 ⊆ unitInterval := Ioo_subset_Icc_self
  obtain ⟨q, hq, eq⟩ : ∃ q : RawCurve, (∀ u : unitInterval, q u = F u) ∧ Curve.ofFun F = Curve.ofRaw q :=
    ⟨⟨fun u => F u, cF.domRestrict⟩, fun _ => rfl, IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl⟩
  have hL := IGBlueprint.Lib.N15_1.clock_pos_of (p := q) (by
    rw [show q 0 = F 0 from hq 0, show q 1 = F 1 from hq 1, F0, F1]
    exact OnePoint.coe_ne_infty _)
  have run : ∀ t : unitInterval, (Curve.ofFun F).run (IGBlueprint.Lib.N4_3Rep.Phi q t) = F t := by
    intro t
    rw [eq, IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL t, hq]
  have val : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z : ℂ, (Curve.ofFun F).run t = pt (Complex.exp z) := by
    intro t ht
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨t, sI ht⟩
    have r : (Curve.ofFun F).run t = F x := by
      have := run x
      rwa [hx] at this
    have x0 : (0 : ℝ) < x := lt_of_le_of_ne x.2.1 fun h => by
      have : x = 0 := Subtype.ext h.symm
      rw [this, IGBlueprint.Lib.N4_3Rep.Phi_zero q hL] at hx
      exact ht.1.ne (congrArg Subtype.val hx)
    have x1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => by
      have : x = 1 := Subtype.ext h
      rw [this, IGBlueprint.Lib.N4_3Rep.Phi_one q hL] at hx
      exact ht.2.ne' (congrArg Subtype.val hx)
    exact ⟨l x, r.trans (hl x ⟨x0, x1⟩).symm⟩
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).locallyPathConnectedSpace
  have vp : ∀ t : Ioo (0 : ℝ) 1, pt (value ((Curve.ofFun F).run t)) = (Curve.ofFun F).run t ∧
      value ((Curve.ofFun F).run t) ≠ 0 := by
    intro t
    obtain ⟨z, hz⟩ := val t t.2
    rw [hz]
    exact ⟨rfl, Complex.exp_ne_zero z⟩
  have cv : Continuous fun t : Ioo (0 : ℝ) 1 => value ((Curve.ofFun F).run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have c : ContinuousAt value ((Curve.ofFun F).run t) := by
      rw [← (vp t).1]
      exact IGBlueprint.Lib.N1_1.continuousAt_value _
    have k : ContinuousAt (fun s : Ioo (0 : ℝ) 1 => (Curve.ofFun F).run s) t :=
      ((N17_2Window.continuous_run (Curve.ofFun F)).comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (f := fun s : Ioo (0 : ℝ) 1 => (Curve.ofFun F).run s) (x := t) c k
  obtain ⟨g, cg, eg⟩ := exists_log _ cv fun t => (vp t).2
  refine ⟨fun t => if h : t ∈ Ioo (0 : ℝ) 1 then g ⟨t, h⟩ else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have e : (Ioo (0 : ℝ) 1).domRestrict (fun t => if h : t ∈ Ioo (0 : ℝ) 1 then g ⟨t, h⟩ else 0) = g :=
      funext fun t => dif_pos t.2
    rw [e]
    exact cg
  · simp only [dif_pos ht]
    rw [eg]
    exact (vp ⟨t, ht⟩).1

/-- A line lifts the path `expPacked ∘ packedPath`, and its points are a logarithm of that path. -/
theorem lift_fun {a : Passage} (ha : a.line) :
    ∃ G : ℝ → Sph, ContinuousOn G unitInterval ∧ G 0 = pt 0 ∧ G 1 = pole ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (a.pos (logit t))) = G t) ∧
      a.packedLine.map expPacked = Curve.ofFun G := by
  have P := properLine_of_line ha
  have cp := (line_facts P).1
  have cg : ContinuousOn expPacked (packedPath a.pos '' unitInterval) := by
    refine (IGBlueprint.Lib.N34_3.continuousOn_expPacked_gap (range a.pos)).mono ?_
    rw [← IGBlueprint.Lib.N5_2.trace_ofFun cp, ← packedLine_eq]
    exact IGBlueprint.Lib.N34_3.packedLine_trace_sub ⟨P.cont, P.inj, P.lo, P.hi⟩
  have h0 : packedPath a.pos 0 = pt (-1) := by simp [packedPath, phi]
  have h1 : packedPath a.pos 1 = pt 1 := by norm_num [packedPath, phi]
  have s0 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  refine ⟨expPacked ∘ packedPath a.pos, cg.comp cp (mapsTo_image _ _), ?_, ?_, fun t ht => ?_, ?_⟩
  · simp [Function.comp, h0, expPacked]
  · have ne : pt 1 ≠ pt (-1) := fun h => by
      have := OnePoint.coe_injective h
      norm_num at this
    simp [Function.comp, h1, expPacked, ne]
  · have : packedPath a.pos t = packed (a.pos (logit t)) := by
      unfold packedPath phi
      rw [if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2), IGBlueprint.Lib.N29_5.packed_eq]
    simp only [Function.comp]
    rw [this, IGBlueprint.Lib.N34_3.expPacked_packed_gap]
  · rw [packedLine_eq, IGBlueprint.Lib.N77_4Narrow.map_ofFun cp cg]

/-- The points of every lift of a path, from one logarithm `l` of the path. -/
theorem line_of_log {H : ℝ → Sph} {l : ℝ → ℂ} (cH : ContinuousOn H unitInterval) (linj : InjOn l (Ioo 0 1))
    (H0 : H 0 = pt 0) (H1 : H 1 = pole) (cl : ContinuousOn l (Ioo 0 1))
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, pt (Complex.exp (l t)) = H t) :
    (∃ a : Passage, a.line ∧ a.packedLine.map expPacked = Curve.ofFun H ∧ range a.pos = l '' Ioo 0 1) ∧
      ∀ a : Passage, a.line → a.packedLine.map expPacked = Curve.ofFun H →
        ∃ k : ℤ, range a.pos = deck k '' (l '' Ioo 0 1) := by
  have zI : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have oI : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have sI : Ioo (0 : ℝ) 1 ⊆ unitInterval := Ioo_subset_Icc_self
  constructor
  · set a : Passage := ⟨univ, fun u => l (logistic u), 0, 0⟩ with ha
    have cpos : Continuous a.pos := cl.comp_continuous continuous_logistic logistic_mem
    have inja : Function.Injective a.pos := fun x y h =>
      strictMono_logistic.injective (linj (logistic_mem x) (logistic_mem y) h)
    have norm : ∀ t ∈ Ioo (0 : ℝ) 1, (l t).re = Real.log ‖value (H t)‖ := by
      intro t ht
      rw [← hl t ht]
      change (l t).re = Real.log ‖Complex.exp (l t)‖
      rw [Complex.norm_exp, Real.log_exp]
    have l0 : Tendsto (fun t => (l t).re) (𝓝[Ioo (0 : ℝ) 1] 0) atBot := by
      have h1 : Tendsto H (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (pt 0)) := H0 ▸ (cH 0 zI).mono sI
      have h2 : Tendsto (fun t => Complex.exp (l t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => Complex.exp_ne_zero _⟩
        rw [OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hl t ht).symm
      have h3 := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp h2)
      refine h3.congr fun t => ?_
      simp only [Function.comp]
      rw [Complex.norm_exp, Real.log_exp]
    have l1 : Tendsto (fun t => (l t).re) (𝓝[Ioo (0 : ℝ) 1] 1) atTop := by
      have h1 : Tendsto H (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 pole) := H1 ▸ (cH 1 oI).mono sI
      have h2 : Tendsto (fun t => Complex.exp (l t)) (𝓝[Ioo (0 : ℝ) 1] 1) (cocompact ℂ) := by
        have h3 : Tendsto (fun t => pt (Complex.exp (l t))) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 pole) := by
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hl t ht).symm
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.2 h3
      have h4 := Real.tendsto_log_atTop.comp (tendsto_norm_cocompact_atTop.comp h2)
      refine h4.congr fun t => ?_
      simp only [Function.comp]
      rw [Complex.norm_exp, Real.log_exp]
    have line : a.line := by
      refine ⟨rfl, cpos, inja, ?_, ?_⟩
      · exact l0.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_logistic_atBot, Eventually.of_forall logistic_mem⟩)
      · exact l1.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_logistic_atTop, Eventually.of_forall logistic_mem⟩)
    have rng : range a.pos = l '' Ioo 0 1 := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, logistic_mem u, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨logit t, show l (logistic (logit t)) = l t by rw [logistic_logit ht]⟩
    refine ⟨a, line, ?_, rng⟩
    obtain ⟨G, cG, G0, G1, hG, eG⟩ := lift_fun line
    rw [eG]
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, G0, H0]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, G1, H1]
    rw [← hG t ⟨h0, h1⟩, ← hl t ⟨h0, h1⟩]
    show pt (Complex.exp (l (logistic (logit t)))) = _
    rw [logistic_logit ⟨h0, h1⟩]
  · intro a ha hX
    obtain ⟨G, cG, G0, G1, hG, eG⟩ := lift_fun ha
    obtain ⟨lR, clR, hR⟩ := run_log cH H0 H1 hl
    have cla : ContinuousOn (fun t => a.pos (logit t)) (Ioo 0 1) := by
      refine ha.2.1.comp_continuousOn ?_
      unfold logit
      refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht => ?_) fun t ht => ?_
      · exact (sub_pos.2 ht.2).ne'
      · exact (div_pos ht.1 (sub_pos.2 ht.2)).ne'
    have e : Curve.ofFun G = Curve.ofFun H := eG.symm.trans hX
    obtain ⟨k, hk⟩ := (log_range cG G0 G1 cla hG clR (fun t ht => by rw [e]; exact hR t ht)).1
    obtain ⟨j, hj⟩ := (log_range cH H0 H1 cl hl clR hR).1
    have rng : range a.pos = (fun t => a.pos (logit t)) '' Ioo 0 1 := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, logistic_mem u, show a.pos (logit (logistic u)) = a.pos u by rw [logit_logistic]⟩
      · rintro ⟨t, -, rfl⟩
        exact ⟨_, rfl⟩
    refine ⟨k - j, ?_⟩
    have two : ∀ S : Set ℂ, deck (k - j) '' (deck j '' S) = deck k '' S := by
      intro S
      rw [image_image]
      refine image_congr fun z _ => ?_
      unfold deck
      push_cast
      ring
    rw [rng, hk, hj, two]

end IGBlueprint.Lib.N77_4Exchange
