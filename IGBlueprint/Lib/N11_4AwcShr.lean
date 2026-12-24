import IGBlueprint.Lib.N11_4AwcCov

/-!
# Node 11.4, `ChartStepC`: after its last point over the slit or the far levels a side lies on its own shore

`outer`: suppose that this fails, and let `z` be the last time from which on the side is on its shore. The value at `z` is not on the shore of
the other side (`early_apart`, `Arm.sep`). So the chart would leave a flank with a shield for the line, and the rest of the flank, the far levels
and the slit would be cut off from the tip (`cross_low`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_win)
open IGBlueprint.Lib.N11_4Wlk.Rch (shore_wall shore_bar shore_closed ray_off end_win line_pt both_rays two_rays)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord} {k : Key} {U : Set Sph} {f : SphereMap}

/-- The slit with the far levels. -/
def Kt (J : Junction) (k : Key) : Set Sph := k.2.trace ∪ (Win J)ᶜ

theorem kt_closed (J : Junction) (k : Key) : IsClosed (Kt J k) := (trace_closed _).union (isOpen_near J.e _).isClosed_compl

theorem kt_conn (hJ : Fit J) (hk : SlitA J k) : IsPreconnected (Kt J k) :=
  (N11_4Avt.slit_conn k.2).union k.2.finish (finish_mem _) (fun h => hk.finish (near_sub _ (by linarith [hJ.pos]) h))
    (N11_4FrD.far_conn J.e _).isPreconnected

theorem kt_U (D : DomB J S k U) : Disjoint (Kt J k) U := disjoint_left.2 fun _ h h' =>
  dom_sub D h' (h.elim (fun h => slit_gcut h) fun h => far_gcut h)

theorem shore_U (D : DomB J S k U) {A : Set Sph} {t : Side} (h : A ⊆ shoreOf J k t) : Disjoint A U := disjoint_left.2 fun _ h1 h' =>
  dom_sub D h' (shore_gcut (h h1))

theorem start_kt (J : Junction) (k : Key) : k.2.start ∈ Kt J k := Or.inl (start_mem _)

theorem end_kt (hk : SlitA J k) : J.e.turn (pt 0) ∉ Kt J k := fun h => h.elim (end_slit hk) fun h => h (end_win J)

/-- A flank with a shield leaves the window. -/
theorem arm_far (hJ : Fit J) (F : FlanksA J P Z x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) {g : ℝ → Sph} {s τ : ℝ}
    (A : Arm J Z (x.key J .redraw) t g s τ) : ∃ u ∈ Icc 0 τ, g u ∉ Win J := by
  obtain ⟨-, -, g', -, -, h1, -, h2, -⟩ := F.facts.arc t ht
  have h3 : g' 1 ∈ bar J (x.key J .redraw) t := h1 ▸ mem_image_of_mem g' ⟨zero_le_one, le_rfl⟩
  rw [← shore_bar ht, ← A.im] at h3
  obtain ⟨u, hu, e⟩ := h3
  exact ⟨u, hu, fun h => h2 (e ▸ near_sub _ (by linarith [hJ.pos]) h)⟩

theorem opp_opp (t : Side) : t.opp.opp = t := by cases t <;> rfl

theorem side_cases (t t' : Side) : t' = t ∨ t' = t.opp := by cases t <;> cases t' <;> simp [Side.opp]

/-- **After its last point over the slit or the far levels a side lies on its own shore.** -/
theorem outer (X : Ctx J S (x.key J .redraw) U f) (ok : ChdA J x r N₀ B₀) (hP : SeatA J P Z) (F : FlanksA J P Z x) (hR : RestA J x)
    (hS : SplitB J Z x) (hH : HullS J Z S) (s : Side) {b : ℝ} (hb : 0 ≤ b) (hK : ∀ y > b, Vl f s y ∉ Kt J (x.key J .redraw)) :
    ∀ y > b, Vl f s y ∈ shoreOf J (x.key J .redraw) (arriveSide J.e s) := by
  have hJ := X.ok
  set k := x.key J .redraw with hkd
  set t := arriveSide J.e s with htd
  have hw : ∀ y > b, Vl f s y ∈ Win J ∧ Vl f s y ∉ k.2.trace := fun y hy =>
    ⟨not_not.1 fun h => hK y hy (Or.inr h), fun h => hK y hy (Or.inl h)⟩
  have hc := X.vl_cont s
  by_contra hcon
  push Not at hcon
  obtain ⟨y₀, hy₀, hy₁⟩ := hcon
  obtain ⟨Y, hY0, hY⟩ := orient X ok hP F hR hS hH s
  set A : Set ℝ := {y | b < y ∧ Vl f s y ∉ shoreOf J k t} with hA
  have hAb : BddAbove A := ⟨Y, fun y hy => not_lt.1 fun h => hy.2 (hY y h.le)⟩
  have hAn : A.Nonempty := ⟨y₀, hy₀, hy₁⟩
  set z₀ := sSup A with hz₀
  have hbz : b < z₀ := lt_of_lt_of_le hy₀ (le_csSup hAb ⟨hy₀, hy₁⟩)
  have hz0 : 0 < z₀ := hb.trans_lt hbz
  have hafter : ∀ z > z₀, Vl f s z ∈ shoreOf J k t := fun z hz => not_not.1 fun h => not_le.2 hz (le_csSup hAb ⟨hbz.trans hz, h⟩)
  have hzA : Vl f s z₀ ∈ shoreOf J k t := by
    refine (shore_closed J k t).mem_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z₀))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hafter z hz
  have hall : ∀ z ≥ z₀, Vl f s z ∈ shoreOf J k t := fun z hz => by
    rcases (show z₀ ≤ z from hz).eq_or_lt with h | h
    · rw [← h]; exact hzA
    · exact hafter z h
  obtain ⟨hzw, hzT⟩ := hw z₀ hbz
  have hzcl : Vl f s z₀ ∈ closure half := X.im_cl (line_cl _)
  have hze : Vl f s z₀ ≠ J.e.turn (pt 0) := X.ne_end _
  -- the value at `z₀` is not on the shore of a flank with a shield on the other side
  have hc1 : J.e.wallValue (J.p.wall t.opp) ≠ 0 → Vl f s z₀ ∉ shoreOf J k t.opp := by
    intro ht' h
    obtain ⟨g', s', τ', A'⟩ := exists_arm hS ht'
    obtain ⟨v', hv', e'⟩ := (A'.im.symm ▸ h : Vl f s z₀ ∈ g' '' Icc 0 τ')
    have hv0 : 0 < v' := hv'.1.lt_of_ne fun h => hze (by rw [← e', ← h, A'.zero])
    have hvs : v' < s' := by
      by_contra h
      refine A'.sep v' ⟨not_lt.1 h, hv'.2⟩ (e' ▸ hzw) ?_
      rw [opp_opp, e']; exact hzA
    have a2 : Along J x t.opp (Vl f s z₀) := e' ▸ along_arm hJ F ht' A' hv0 hvs.le
    refine hze (early_apart hR ok ?_ a2)
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · have h1 := hzA
      rw [shore_wall ht] at h1
      obtain ⟨a, ha, e⟩ := ray_form s h1 hzw
      have ha0 : a ≠ 0 := by rintro rfl; exact hze (by rw [e]; simp [realPt])
      have ha' : s.sign * a < 0 := ha.lt_of_ne (mul_ne_zero (by cases s <;> simp [Side.sign]) ha0)
      have hn : J.e.turn (realPt a) ∈ J.e.near (-(6 * J.L)) := by
        rw [← e, ← e']; exact near_sub _ (by linarith [hJ.pos]) (A'.near v' ⟨hv0.le, hvs.le⟩)
      rw [e]
      refine along_ray hJ F X.slit s ht ha' hn fun θ hθ => ?_
      rcases hθ.2.eq_or_lt with h | h
      · rw [h, one_mul, ← e]; exact hzT
      · obtain ⟨z, hz, ez⟩ := cover_ray X s (z₀ := z₀) (fun z hz => ⟨by
          have := hall z hz
          rw [shore_wall ht] at this
          exact ray_off t this, (hw z (hbz.trans_le hz)).1⟩) ha0 e hθ.1 h
        rw [← ez]; exact (hw z (hbz.trans hz)).2
    · obtain ⟨g, s₁, τ, A₁⟩ := exists_arm hS ht
      obtain ⟨v, hv, e⟩ := (A₁.im.symm ▸ hzA : Vl f s z₀ ∈ g '' Icc 0 τ)
      have hv0 : 0 < v := hv.1.lt_of_ne fun h => hze (by rw [← e, ← h, A₁.zero])
      have hvs : v < s₁ := by
        by_contra h'
        exact A₁.sep v ⟨not_lt.1 h', hv.2⟩ (e ▸ hzw) (e ▸ h)
      exact e ▸ along_arm hJ F ht A₁ hv0 hvs.le
  -- a time just before `z₀`
  have hev : ∀ᶠ z in 𝓝 z₀, (J.e.wallValue (J.p.wall t.opp) ≠ 0 → Vl f s z ∉ shoreOf J k t.opp) ∧
      (J.e.wallValue (J.p.wall t) = 0 → Vl f s z ∉ closure t.opp.physicalRay) := by
    refine Eventually.and ?_ ?_
    · by_cases ht' : J.e.wallValue (J.p.wall t.opp) = 0
      · exact Eventually.of_forall fun _ h => absurd ht' h
      · filter_upwards [hc.continuousAt.eventually ((shore_closed J k t.opp).isOpen_compl.mem_nhds (hc1 ht'))] with z hz _ using hz
    · by_cases ht : J.e.wallValue (J.p.wall t) = 0
      · have h1 := hzA
        rw [shore_wall ht] at h1
        filter_upwards [hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds fun h => hze (both_rays h1 h hzw))] with z hz _ using hz
      · exact Eventually.of_forall fun _ h => absurd h ht
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨z, hz, hzε⟩ := exists_lt_of_lt_csSup hAn (show z₀ - ε < sSup A by linarith)
  have hzz : z < z₀ := (le_csSup hAb hz).lt_of_ne fun h => hz.2 (h ▸ hzA)
  obtain ⟨q1, q2⟩ := hεz z (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨hz1, hz2⟩ := hw z hz.1
  have hline : Vl f s z ∉ half := by
    rcases X.line_im hz1 hz2 with h | ⟨t', ht', h⟩
    · exact h
    · rcases side_cases t t' with rfl | rfl
      · exact absurd h hz.2
      · exact absurd h (q1 ht')
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rcases two_rays (X.im_cl (line_cl _)) hline t with h | h
    · exact hz.2 (by rw [shore_wall ht]; exact h)
    · exact q2 ht h
  · obtain ⟨g, s₁, τ, A₁⟩ := exists_arm hS ht
    obtain ⟨v, hv, e⟩ := (A₁.im.symm ▸ hzA : Vl f s z₀ ∈ g '' Icc 0 τ)
    have hv0 : 0 < v := hv.1.lt_of_ne fun h => hze (by rw [← e, ← h, A₁.zero])
    have hsub : Icc v τ ⊆ Icc 0 τ := Icc_subset_Icc hv.1 le_rfl
    have hgs : g '' Icc v τ ⊆ shoreOf J k t := A₁.im ▸ image_mono hsub
    obtain ⟨u, hu, hun⟩ := arm_far hJ F ht A₁
    have huv : v ≤ u := by
      by_contra h
      have hu0 : 0 < u := hu.1.lt_of_ne fun h' => hun (by rw [← h', A₁.zero]; exact end_win J)
      obtain ⟨z', hz', e'⟩ := cover_arm X A₁ s hall hv e.symm hu0 (not_le.1 h)
      exact hun (e' ▸ (hw z' (hbz.trans hz')).1)
    refine X.cross_low s (hb.trans_lt hz.1) hzz hline hz1 (N := Kt J k ∪ g '' Icc v τ)
      ((kt_conn hJ X.slit).union (g u) (Or.inr hun) (mem_image_of_mem g ⟨huv, hu.2⟩) (isPreconnected_Icc.image _ (A₁.cont.mono hsub)))
      ((kt_U X.dom).union_left (shore_U X.dom hgs)) ?_ ?_ ?_ (Or.inr ⟨v, ⟨le_rfl, hv.2⟩, e⟩) (Or.inl (start_kt J k))
    · rintro p ((hp | hp) | hp) hpw
      · exact X.slitCl hp
      · exact absurd hpw hp
      · exact X.shore t (hgs hp)
    · rintro (h | h)
      · exact end_kt X.slit h
      · exact A₁.end_off hv0 h
    · rintro (h | h)
      · exact hK z hz.1 h
      · exact hz.2 (hgs h)

end Lib.N11_4Awc
end IGBlueprint
