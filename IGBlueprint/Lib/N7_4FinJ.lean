import IGBlueprint.Lib.N7_4FinI
import IGBlueprint.Lib.N7_4FinH
import IGBlueprint.Lib.N7_3FinRem
import IGBlueprint.Lib.N9_3FinOrient
import IGBlueprint.Lib.N7_3FinDone

/-!
# Node 7.4: the region beyond a line

`reg_fin`, `reg_inf`: the region that remains beyond a stage which fits, for a finite and for an infinite
lifetime: its chart, the field read in it, and the heights of this field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Cls Fit FRel Trav Last Facts shut realPt_inj mem_opp sign_opp)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {f : SphereMap} {P : Curve}

theorem cont_real (h : Emb f) : Continuous fun y : ℝ => f (realPt y) :=
  h.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    fun y => N7_3Fin.realPt_mem y

theorem real_mem {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : ∃ v : ℝ, 0 < s.sign * v ∧ p = realPt v := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨v, hv, rfl⟩

/-- The closed ray with the point at infinity. -/
theorem closed_ray (s : Side) : IsClosed {p : Sph | p = pole ∨ ∃ y : ℝ, 0 ≤ s.sign * y ∧ p = realPt y} := N7_3Fin.isClosed_rayC s

theorem tendsto_real_pole {g : ℕ → ℝ} (h : Tendsto (fun n => |g n|) atTop atTop) :
    Tendsto (fun n => realPt (g n)) atTop (𝓝 pole) := (N9_3Fin.tendsto_realPt (l := map g atTop) h).comp tendsto_map

/-- Before the preimage of the root the chart follows the opposite ray. -/
theorem off_of_trav (h : Trav s f P) (hp : pole ∉ P.trace) {y₁ : ℝ} (h1 : f (realPt y₁) = pt 0)
    (hy₁ : s.sign * y₁ ≤ 0) {y : ℝ} (hy : s.sign * y < s.sign * y₁) :
    f (realPt y) ∈ s.opp.physicalRay := by
  set A : Set ℝ := {y | s.sign * y < s.sign * y₁}
  have hAc : IsPreconnected A := by
    have h2 : A = (fun y => s.sign * y) ⁻¹' Iio (s.sign * y₁) := rfl
    have h3 : Convex ℝ A := by
      rw [h2]
      exact (convex_Iio _).is_linear_preimage ⟨fun a b => mul_add _ _ _, fun c a => by
        simp only [smul_eq_mul]; ring⟩
    exact h3.isPreconnected
  have hc := cont_real h.emb
  have hC1 : IsClosed {y : ℝ | f (realPt y) ∈ P.trace} := (N19_2.isCompact_trace P).isClosed.preimage hc
  have hC2 := (closed_ray s.opp).preimage hc
  have hcov : ∀ y ∈ A, f (realPt y) ∈ s.opp.physicalRay ∨ f (realPt y) ∈ P.trace := fun y hy => by
    have h2 : f (realPt y) ∈ f '' shut s := ⟨_, ⟨y, (lt_of_lt_of_le hy hy₁).le, rfl⟩, rfl⟩
    rw [h.left] at h2
    exact h2
  have hsub : A ⊆ {y : ℝ | f (realPt y) ∈ P.trace} ∪
      (fun y : ℝ => f (realPt y)) ⁻¹' {p : Sph | p = pole ∨ ∃ y : ℝ, 0 ≤ s.opp.sign * y ∧ p = realPt y} :=
    fun y hy => (hcov y hy).symm.imp id fun h2 => by
      obtain ⟨v, hv, e⟩ := real_mem h2
      exact .inr ⟨v, hv.le, e⟩
  by_contra hcon
  have hyA : y ∈ A := hy
  have hy1 : f (realPt y) ∈ P.trace := (hcov y hyA).resolve_left hcon
  -- far away the chart is on the ray
  have hfar : ∃ z ∈ A, f (realPt z) ∉ P.trace := by
    have h2 : Tendsto (fun n : ℕ => f (realPt (-(s.sign * n)))) atTop (𝓝 (f pole)) := by
      have h3 : Tendsto (fun n : ℕ => realPt (-(s.sign * n))) atTop (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_real_pole ?_, Eventually.of_forall fun n =>
          N7_3Fin.realPt_mem _⟩
        have h4 : (fun n : ℕ => |-(s.sign * (n : ℝ))|) = fun n : ℕ => (n : ℝ) := by
          funext n
          rw [abs_neg, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, Nat.abs_cast]
        rw [h4]
        exact tendsto_natCast_atTop_atTop
      exact (h.emb.cont pole N17_2Chart.pole_mem).tendsto.comp h3
    rw [h.emb.inf] at h2
    have h3 : ∀ᶠ n : ℕ in atTop, f (realPt (-(s.sign * n))) ∉ P.trace :=
      h2.eventually ((N19_2.isCompact_trace P).isClosed.isOpen_compl.mem_nhds hp)
    obtain ⟨n, hn1, hn2⟩ := (h3.and (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (-(s.sign * y₁))))).exists
    refine ⟨_, ?_, hn1⟩
    show s.sign * -(s.sign * (n : ℝ)) < _
    have := N7_3Fin.sign_sq s
    have e : s.sign * -(s.sign * (n : ℝ)) = -((s.sign * s.sign) * n) := by ring
    rw [e, this]
    linarith
  obtain ⟨z, hzA, hz⟩ := hfar
  obtain ⟨x, hxA, hx1, hx2⟩ := (isPreconnected_closed_iff.1 hAc) _ _ hC1 hC2 hsub ⟨y, hyA, hy1⟩
    ⟨z, hzA, by
      obtain ⟨v, hv, e⟩ := real_mem ((hcov z hzA).resolve_right hz)
      exact .inr ⟨v, hv.le, e⟩⟩
  rcases hx2 with hx2 | ⟨v, hv, hx2⟩
  · exact h.emb.ne_pole x hx2
  · rcases hv.lt_or_eq with hv | hv
    · exact disjoint_left.1 h.walk.off hx1 (by rw [show f (realPt x) = _ from hx2]; exact ⟨v, hv, rfl⟩)
    · have hv0 : v = 0 := by
        rcases mul_eq_zero.1 hv.symm with h2 | h2
        · exact absurd h2 (N7_3Fin.sign_ne _)
        · exact h2
      have h2 : f (realPt x) = f (realPt y₁) := by
        rw [h1, show f (realPt x) = _ from hx2, hv0, N7_3Fin.realPt_zero]
      have h3 := realPt_inj (h.emb.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h2)
      have h4 : s.sign * x < s.sign * y₁ := hxA
      rw [h3] at h4
      exact lt_irrefl _ h4

/-- Preimages of finite sets under a chart. -/
theorem finite_pre (h : Emb f) {S : Set ℝ} (hS : S.Finite) :
    {y : ℝ | ∃ z ∈ S, f (realPt y) = realPt z}.Finite := by
  have h1 : (realPt '' S).Finite := hS.image _
  refine (h1.preimage (f := fun y : ℝ => f (realPt y)) fun y _ z _ e => ?_).subset ?_
  · exact realPt_inj (h.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) e)
  · rintro y ⟨z, hz, e⟩
    exact ⟨z, hz, e.symm⟩

/-- The heights `B` in the region beyond the line `c` of the word `v`, in the chart `ζ`. -/
def Hts (k : ℝ) (s : Side) (v : Word) (c : Curve) (ζ : SphereMap) (B : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (∀ z, ζ (realPt y) = realPt z → realPt z ∉ c.trace → B y = v.heights k z) ∧
    (ζ (realPt y) ∈ c.trace → B y = -(s.sign * lam k))

theorem oword_heights (hk : 0 < k) (s : Side) (w : Word) (e : ℝ) :
    Aeq ((oword k s w e).heights k) fun y => w.heights k (y + e) + hh k s := by
  unfold oword
  rw [wdOf_eq (up_valid (base_valid k w) _)]
  exact wdOf_heights hk ⟨_, up_valid (base_valid k w) (hh k s)⟩ e

/-- The heights before the root of the line. -/
theorem Hts.dat (hk : 0 < k) {w : Word} {e : ℝ} {c : Curve} {ζ : SphereMap} {B : ℝ → ℝ} (hζ : Emb ζ)
    (hc : Disjoint c.trace s.opp.physicalRay) (h : Hts k s (oword k s w e) c ζ B) {y₁ : ℝ}
    (hoff : ∀ y : ℝ, s.sign * y < s.sign * y₁ → ζ (realPt y) ∈ s.opp.physicalRay) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, s.sign * y < s.sign * y₁ → ∀ v : ℝ,
      ζ (realPt y) = realPt v → B y = w.heights k (v + e) + hh k s := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨S', hS', h'⟩ := oword_heights hk s w e
  refine ⟨S ∪ _, hS.union (finite_pre hζ hS'), fun y hy hy1 v hv => ?_⟩
  rw [mem_union, not_or] at hy
  have h1 : realPt v ∉ c.trace := fun hm => disjoint_left.1 hc hm (hv ▸ hoff y hy1)
  rw [(h y hy.1).1 v hv h1]
  exact h' v fun hm => hy.2 ⟨v, hm, hv⟩

variable {w : Word} {e : ℝ} {a : Stage}

/-- **The region beyond a line of finite lifetime.** -/
theorem reg_fin (hk : 0 < k) (hF : Fit s (oword k s w e) a) (hl : a.life ≠ ⊤) :
    ∃ y₁, s.sign * y₁ ≤ 0 ∧ RegData k s w e (fun g => a.active k g a.life.toNNReal)
        (a.zipChart a.life.toNNReal) (base k (a.reword (oword k s w e) a.life.toNNReal)) y₁ ∧
      Trav s (a.zipChart a.life.toNNReal) a.path ∧ pole ∉ a.path.trace ∧
      Hts k s (oword k s w e) a.path (a.zipChart a.life.toNNReal)
        ((a.reword (oword k s w e) a.life.toNNReal).heights k) := by
  obtain ⟨x, hX, hrw, hord⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  have hT := hX.trav
  have h1 : pt 0 ∈ (a.zipChart a.life.toNNReal) '' shut s := by
    rw [hT.left]
    exact .inr (hT.walk.start ▸ N7_3Fin.start_mem _)
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, h1⟩ := h1
  have hoff := fun {y : ℝ} hy => off_of_trav hT hX.pole_tr h1 hy₁ (y := y) hy
  have hH : Hts k s (oword k s w e) a.path (a.zipChart a.life.toNNReal)
      ((a.reword (oword k s w e) a.life.toNNReal).heights k) := by
    rw [hrw]
    exact hX.heights k (N5_2.word_ordered _ _ _ _)
  exact ⟨y₁, hy₁, ⟨hT.emb, fun g => hX.frel g, base_valid _ _, h1, fun y hy => hoff hy,
    hH.dat hk hT.emb hT.walk.off fun y hy => hoff hy⟩, hT, hX.pole_tr, hH⟩

/-- **The region beyond a line of infinite lifetime.** -/
theorem reg_inf (hk : 0 < k) {c : Curve} {q : Pocket} (h : Side1 s c q) :
    RegData k s w e (q.inPocket k) q.chart (pst h.chord (oword k s w e) k) 0 ∧ Last s q.chart c ∧
      Hts k s (oword k s w e) c q.chart (q.pocketHeights (oword k s w e) k) := by
  have hoff : ∀ y : ℝ, s.sign * y < s.sign * 0 → q.chart (realPt y) ∈ s.opp.physicalRay := fun y hy =>
    h.to_opp (by
      show 0 < s.opp.sign * y
      rw [sign_opp]
      linarith)
  have hH : Hts k s (oword k s w e) c q.chart (q.pocketHeights (oword k s w e) k) := by
    refine ⟨{0}, finite_singleton _, fun y hy => ⟨fun z hz hzc => ?_, fun hm => ?_⟩⟩
    · unfold Pocket.pocketHeights
      by_cases hys : y ∈ q.side.ray
      · rw [ite_eq_left hys]
        unfold Pocket.atReal
        rw [hz]
        rfl
      · refine absurd (h.right (x := y) ?_) (hz ▸ hzc)
        rw [h.side] at hys
        have : ¬ 0 < s.opp.sign * y := hys
        rw [sign_opp] at this
        linarith
    · unfold Pocket.pocketHeights
      rw [ite_eq_right fun hys => ?_, h.side, sign_opp]
      · ring
      · rw [h.side] at hys
        exact disjoint_left.1 h.walk.off hm (h.to_opp hys)
  refine ⟨⟨h.emb, fun g => h.frel g, pst_valid h.chord _ k, ?_, hoff, ?_⟩, h.last, hH⟩
  · rw [N7_3Fin.realPt_zero]; exact h.ends.1
  · exact hH.dat hk h.emb h.walk.off hoff

/-- The law of a field read from a second point. -/
theorem word_law_up (hk : 0 < k) (v : Word) (d o : ℝ) :
    (v.field k).map (fun h => shiftField o (shift h d)) = ((up (base k v) d).word k o 0).field k := by
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  exact (law_up hk (base_valid k v) (N4_5J.marks_fin v) (N7_1F.gff_word k v)
    ⟨_, N7_1F.mean_spec k v⟩ d o).2

end IGBlueprint.Lib.N7_4Fin
