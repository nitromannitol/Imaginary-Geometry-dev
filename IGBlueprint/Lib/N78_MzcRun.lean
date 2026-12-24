import IGBlueprint.Lib.N78_MzcLog
import IGBlueprint.Lib.N78_MzcLen
import IGBlueprint.Lib.N78_MzlRun

/-!
# Node 78.1, `cx_mass`, the lens step: the runs are carried to the lens

`runs`: off finitely many points of the edge every run of a line on the sheet `k` at the edge of the last chamber is a run in the lens on the sheet `k + N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Bds
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N79_1Rul (place edge_place wall_cont place_cont chart_inj)
open IGBlueprint.Lib.N78_Mzl (Clear RunC clear_fin run_cont)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {l : Lens} {F : SphereMap}

/-- The point of the outer edge at the height `y` is the boundary point at the angle of `y`. -/
theorem edge_point (hI : I.marked) (hc : I.outer.diskChart = (Datum.bare e m).diskChart) (y : ℝ) :
    I.logPoint ((I.modulus : ℂ) + (y : ℂ) * Complex.I) = Datum.edge e m (I.edgeAngle y) := by
  have := N79_1Pos.edge_near hI.2.2.2.1 y
  have hmap := hI.2.2.2.2.1
  obtain ⟨-, -, -, hext, -⟩ := id hI.1
  have hm := hI.2.2.2.1
  set w₀ : ℂ := (I.modulus : ℂ) + (y : ℂ) * Complex.I with hw₀
  have a1 : Tendsto I.logPoint (𝓝[I.openStrip] w₀) (𝓝 (I.logPoint w₀)) := by
    have h1 : Tendsto (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) (𝓝[I.openStrip] w₀) (𝓝[pt '' AnnularCut.ring I.modulus] pt (Complex.exp (w₀ - (I.modulus : ℂ)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => mem_image_of_mem _ (N78_Member.exp_sub_mem_ring I hw)⟩
      exact ((OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)))).tendsto w₀).mono_left nhdsWithin_le_nhds
    have h2 : pt (Complex.exp (w₀ - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := mem_closure_iff_nhdsWithin_neBot.2 (h1.neBot)
    exact ((hmap.2 _ h2).mono subset_closure).tendsto.comp h1
  have a2 : Tendsto (fun w => I.outer.diskChart (pt (Complex.exp (I.diskLift w)))) (𝓝[I.openStrip] w₀) (𝓝 (I.outer.diskChart (pt (cis (I.edgeAngle y))))) := by
    have h1 : Tendsto (fun w => pt (Complex.exp (I.diskLift w))) (𝓝[I.openStrip] w₀) (𝓝 (pt (cis (I.edgeAngle y)))) :=
      (((OnePoint.continuous_coe.comp Complex.continuous_exp).tendsto _).comp (edge_lift hI y))
    refine ((hext.2 _ (Piece.cis_mem_cl _)).mono subset_closure).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun w hw => ?_⟩)
    refine ⟨_, ?_, rfl⟩
    rw [(N78_Member.diskLift_spec I hI).2.1 w hw]
    exact mem_ball_zero_iff.2 (chart_log hI hw).2.1
  have a3 : Tendsto (fun w => I.outer.diskChart (pt (Complex.exp (I.diskLift w)))) (𝓝[I.openStrip] w₀) (𝓝 (I.logPoint w₀)) :=
    a1.congr' (eventually_nhdsWithin_of_forall fun w hw => by
      show _ = I.outer.diskChart (pt (Complex.exp (I.diskLift w)))
      rw [(N78_Member.diskLift_spec I hI).2.1 w hw, (chart_log hI hw).2.2])
  rw [tendsto_nhds_unique a3 a2, hc]; rfl

/-- A point which the lines pass finitely often is seen at finitely many angles. -/
theorem seen_fin (hS : ∀ x, SideReads e m x) {q : Sph} (hT : ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = q}.Finite) (a b : ℝ) :
    {x ∈ Icc a b | Datum.edge e m x = q}.Finite := by
  have one : ∀ {S : Set ℝ}, Reads e m S → {x ∈ S | Datum.edge e m x = q}.Finite := by
    rintro S ⟨j, τ, -, hd, hr⟩
    have hi : InjOn τ S := hd.elim StrictMonoOn.injOn StrictAntiOn.injOn
    refine Set.Finite.of_finite_image ((hT j).subset ?_) (hi.mono fun x hx => hx.1)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Ico_subset_Icc_self (hr x hx.1).1, (hr x hx.1).2.trans hx.2⟩
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun x hx => hx.1
  obtain ⟨ε, hε, h1, h2⟩ := hS x
  rw [accPt_iff_frequently_nhdsNE] at hx
  refine hx ?_
  have g0 : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - ε) (x + ε) := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have g1 : ∀ᶠ y in 𝓝[≠] x, y ∉ ({x' ∈ Ioo (x - ε) x | Datum.edge e m x' = q} ∪ {x' ∈ Ioo x (x + ε) | Datum.edge e m x' = q}) := by
    have hfin := (one h1).union (one h2)
    refine mem_nhdsWithin_of_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds ?_)
    rintro (h | h)
    · exact lt_irrefl _ h.1.2
    · exact lt_irrefl _ h.1.1
  filter_upwards [g0, g1, eventually_mem_nhdsWithin] with y k0 k1 k3 k4
  rcases lt_or_gt_of_ne k3 with h | h
  · exact k1 (Or.inl ⟨⟨k0.1, h⟩, k4.2⟩)
  · exact k1 (Or.inr ⟨⟨h, k0.2⟩, k4.2⟩)

/-- The angle of the edge point `t`. -/
def ang (I : AnnularCut) (D : Chamber) (t : ℝ) : ℝ := I.edgeAngle (place D t)

/-- What is used of the edge of the last chamber. -/
structure Edg (I : AnnularCut) (D : Chamber) (A : Curve) (second : Bool) : Prop where
  mark : I.marked
  mem : D ∈ I.disks A second
  far : pole ∉ closure D.U
  inner : ∃ E : Finset ℝ, ∀ t : ℝ, t ∉ E → D.chart (realPt t) ∈ I.oneEdge → ∃ s s' : ℝ, t ∈ Ioo s s' ∧ ∀ x ∈ Ioo s s', x ≠ 0 ∧ D.chart (realPt x) ∈ I.oneEdge
  bdd : ∃ c d : ℝ, ∀ t, D.chart (realPt t) ∈ I.oneEdge → place D t ∈ Icc c d

theorem Edg.ang_inj (h : Edg I D A second) : InjOn (ang I D) {t | D.chart (realPt t) ∈ I.oneEdge} := fun t ht t' ht' e => by
  have h1 := (I.edgeAngle_mono h.mark).injective e
  have h2 : D.chart (realPt t) = D.chart (realPt t') := by rw [edge_place ht, edge_place ht', h1]
  have h3 := chart_inj h.mem.2.1 (N9_8.realPt_mem_closure_half t) (N9_8.realPt_mem_closure_half t') h2
  exact Complex.ofReal_injective (OnePoint.coe_injective h3)

theorem Edg.fin (h : Edg I D A second) {B : Set ℝ} (hB : ∀ a b, (Icc a b ∩ B).Finite) : {t | D.chart (realPt t) ∈ I.oneEdge ∧ ang I D t ∈ B}.Finite := by
  obtain ⟨c, d, hcd⟩ := h.bdd
  refine Set.Finite.of_finite_image ((hB (I.edgeAngle c) (I.edgeAngle d)).subset ?_) (h.ang_inj.mono fun t ht => ht.1)
  rintro _ ⟨t, ht, rfl⟩
  have hm := (I.edgeAngle_mono h.mark).monotone
  exact ⟨⟨hm (hcd t ht.1).1, hm (hcd t ht.1).2⟩, ht.2⟩

/-- **The runs are carried to the lens.** -/
theorem runs (h : Edg I D A second) (hf : Piece.Fit e m) (hc : I.outer.diskChart = (Datum.bare e m).diskChart) (hR : Rdg I D l F) (hO : Once m)
    (hS : ∀ x, SideReads e m x) (hT0 : ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = look l (pt 0)}.Finite)
    (hT1 : ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = look l pole}.Finite) :
    ∃ (N : ℤ) (E₀ : Finset ℝ), ∀ t : ℝ, t ∉ E₀ → D.chart (realPt t) ∈ I.oneEdge →
      ∀ (i : Bool) (k : ℤ) (up : Bool), ReadAt e m I D t i k up → Carried e m l F i (k + N) up t := by
  have hI := h.mark
  have ho : Off m := ⟨hf.off_pole, fun j t _ => hf.off_zero j t⟩
  have hL : Logs e m := ⟨Piece.logChart_spec e m hf, Piece.lineLift_spec e m hf⟩
  obtain ⟨N, hN⟩ := one_shift hI hf hc hR
  obtain ⟨E, hE⟩ := h.inner
  have f0 := h.fin (B := {x | ¬ Clear e m false 2 x}) fun a b => (clear_fin hS false 2 a b).subset fun x hx => ⟨hx.1, hx.2⟩
  have f1 := h.fin (B := {x | ¬ Clear e m true 2 x}) fun a b => (clear_fin hS true 2 a b).subset fun x hx => ⟨hx.1, hx.2⟩
  have f2 := h.fin (B := {x | Datum.edge e m x = look l (pt 0)}) fun a b => (seen_fin hS hT0 a b).subset fun x hx => ⟨hx.1, hx.2⟩
  have f3 := h.fin (B := {x | Datum.edge e m x = look l pole}) fun a b => (seen_fin hS hT1 a b).subset fun x hx => ⟨hx.1, hx.2⟩
  have hsee : ∀ t, D.chart (realPt t) ∈ I.oneEdge → look l (F (realPt t)) = Datum.edge e m (ang I D t) := fun t ht => by
    rw [hR.same _ (N9_8.realPt_mem_closure_half t), edge_place ht]
    exact edge_point hI hc _
  refine ⟨N, E ∪ (f0.toFinset ∪ f1.toFinset ∪ f2.toFinset ∪ f3.toFinset), fun t hE₀ ht i k up hr => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq, not_or, not_and, not_not] at hE₀
  obtain ⟨g, ⟨⟨g0, g1⟩, g2⟩, g3⟩ := hE₀
  obtain ⟨s, s', hs, hss⟩ := hE t g ht
  have hcl : Clear e m i 2 (ang I D t) := by cases i; exacts [g0 ht, g1 ht]
  obtain ⟨y, hy, hrun⟩ := hr
  have hy' : place D t = y := by
    unfold N79_1Rul.place; rw [hy]
    show ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  rw [← hy'] at hrun
  obtain ⟨ε, hε, τ, hτ, -, hval, hdir⟩ := run_cont ho hL hO hcl hrun
  obtain ⟨ε', hε', j', τ', -, -, hrd, -⟩ := hcl
  have hFc : Continuous fun x : ℝ => F (realPt x) :=
    hR.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N9_8.realPt_mem_closure_half x
  have hac : ContinuousAt (ang I D) t := (I.edgeAngle_continuous hI).continuousAt.comp (place_cont h.mem.2.1 h.far t)
  have hgood : ∀ᶠ x in 𝓝 t, x ∈ Ioo s s' ∧ ang I D x ∈ Ioo (ang I D t - ε) (ang I D t + ε) ∧ ang I D x ∈ Ioo (ang I D t - ε') (ang I D t + ε') ∧ F (realPt x) ≠ pole ∧ F (realPt x) ≠ pt 0 := by
    refine Filter.Eventually.and (Ioo_mem_nhds hs.1 hs.2) ((hac.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and ((hac.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
      ((hFc.continuousAt.eventually_ne ?_).and (hFc.continuousAt.eventually_ne ?_))))
    · exact fun h' => g3 ht (by rw [← hsee t ht, h'])
    · exact fun h' => g2 ht (by rw [← hsee t ht, h'])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hgood
  have hδ' : ∀ x ∈ Ioo (t - δ) (t + δ), _ := fun x hx => hδ' (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hmono : StrictMonoOn (ang I D) (Ioo (t - δ) (t + δ)) := fun a ha b hb hab =>
    I.edgeAngle_mono hI (place_mono h.mem (fun x hx => (hss x hx).2) (hδ' a ha).1 (hδ' b hb).1 hab)
  have hmaps : MapsTo (ang I D) (Ioo (t - δ) (t + δ)) (Ioo (ang I D t - ε) (ang I D t + ε)) := fun x hx => (hδ' x hx).2.1
  refine ⟨t - δ, t + δ, ⟨by linarith, by linarith⟩, τ ∘ ang I D, hτ.comp (fun x _ => ((I.edgeAngle_continuous hI).continuousAt.comp (place_cont h.mem.2.1 h.far x)).continuousWithinAt) hmaps, ?_, fun x hx => ?_⟩
  · cases up
    · exact fun a ha b hb hab => (show StrictAntiOn τ _ from hdir) (hmaps ha) (hmaps hb) (hmono ha hb hab)
    · exact fun a ha b hb hab => (show StrictMonoOn τ _ from hdir) (hmaps ha) (hmaps hb) (hmono ha hb hab)
  · obtain ⟨k1, k2, k5, k3, k4⟩ := hδ' x hx
    have hxe := (hss x k1).2
    obtain ⟨v1, v2⟩ := hval _ k2
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 k3
    have e1 : localCoord F x = u := by show value (F (realPt x)) = u; rw [← hu]; rfl
    have hpt : F (realPt x) = pt (localCoord F x) := by rw [e1]; exact hu.symm
    have hne : Datum.edge e m (ang I D x) ≠ pole := (hrd _ k5).2 ▸ ho.pole j' _ (hrd _ k5).1
    have h0 : localCoord F x ≠ 0 := fun h0 => k4 (by rw [hpt, h0])
    refine ⟨v1, hpt, ?_, h0, ?_, ?_⟩
    · have := hR.close (N9_8.realPt_mem_closure_half x)
      rw [hpt] at this; exact N59_2Fin.closure_half_im this
    · rw [hsee x hxe]; exact N78_Mzl.run_of_log ho hL hne v1 v2
    · rw [hN x hxe k3 h0 hne]
      show Datum.edgeLog e m (ang I D x) + _ = Datum.lineLift e m i (τ (ang I D x)) + _
      rw [v2]; push_cast; ring

end IGBlueprint.Lib.N78_Mzc
