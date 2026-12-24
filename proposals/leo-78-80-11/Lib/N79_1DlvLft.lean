import IGBlueprint.Lib.N79_1DlvPts
import IGBlueprint.Lib.N79_1DlnGlu
import IGBlueprint.Lib.N79_1RulMovLnd
import IGBlueprint.Lib.N77_3FinThr

/-!
# Node 79.1, line 2 of a grown cut: curves of `J` with the same image in `I`

`lift_eq`: two simple curves of the closed strip of `J` which are read as the same simple curve of `I` are equal, if one of them is off the inner edge at a dense
set of times. The closed reading map is not injective on the inner edge. `part_read`: a piece of a curve of `J` is read as a piece of the curve of `I`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1Dln (Up run_cont)
open IGBlueprint.Lib.N79_1RulMov (first_eq i0 i1)

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- The closed strip on the sphere. -/
def lid (J : AnnularCut) : Set Sph := J.strip ∪ J.base ∪ J.oneEdge

/-- Points with the same reading, one of them off the inner edge, are equal. -/
theorem read_inj (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {x y : Sph} (hx : x ∈ lid J) (hy : y ∈ lid J) (hb : y ∉ J.base)
    (e : read Φc x = read Φc y) : x = y := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have RD := QGrow.read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  have cl : ∀ {z : ℂ}, z.re ∈ Ioo 0 J.modulus → z ∈ Root79Tail.closedStrip J.modulus := fun h => ⟨h.1.le, h.2.le⟩
  have ax : ∀ w : ℂ, w.re = 0 → ((w.im : ℝ) : ℂ) * Complex.I = w := fun w h => by apply Complex.ext <;> simp [h]
  have edge : ∀ {u v : ℂ}, u ∈ Root79Tail.closedStrip J.modulus → v.re = J.modulus → Φc u = Φc v → u.re = J.modulus := fun {u v} hu hv h =>
    (hc.edge u hu).2 (by rw [h]; exact (hc.edge v ⟨by rw [hv]; exact mJ.le, hv.le⟩).1 hv)
  rcases hy with (⟨v, hv, rfl⟩ | hy) | ⟨v, hv, rfl⟩
  · have hv' : v ∈ J.openStrip := hv
    rcases hx with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · have hu' : u ∈ J.openStrip := hu
      have e' : Φc u = Φc v := OnePoint.coe_injective e
      exact congrArg pt (RD.injOn hu' hv' (by rw [← hc.eq hu', ← hc.eq hv', e']))
    · have e' : Φc u = Φc v := OnePoint.coe_injective e
      have h1 := Root79Tail.base_notimg g hc u.im
      rw [ax u hu, e', hc.eq hv'] at h1
      exact absurd ⟨v, hv', rfl⟩ h1
    · have e' : Φc u = Φc v := OnePoint.coe_injective e
      exact absurd (edge (cl hv) hu e'.symm) hv.2.ne
  · exact absurd hy hb
  · have hv' : v.re = J.modulus := hv
    rcases hx with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact absurd (edge (cl hu) hv' (OnePoint.coe_injective e)) hu.2.ne
    · have hu' : u.re = 0 := hu
      have := edge ⟨hu'.ge, hu'.le.trans mJ.le⟩ hv' (OnePoint.coe_injective e)
      exact absurd (hu'.symm.trans this) mJ.ne
    · exact congrArg pt (Root79Tail.edge_inj g hc hu hv' (OnePoint.coe_injective e))

theorem lid_eq (J : AnnularCut) (mJ : 0 < J.modulus) : lid J = pt '' Root79Tail.closedStrip J.modulus := by
  ext x
  constructor
  · rintro ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
    · have hz' : z.re = 0 := hz
      exact ⟨z, ⟨hz'.ge, hz'.le.trans mJ.le⟩, rfl⟩
    · have hz' : z.re = J.modulus := hz
      exact ⟨z, ⟨hz' ▸ mJ.le, hz'.le⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rcases hz.1.lt_or_eq with h0 | h0
    · rcases hz.2.lt_or_eq with h1 | h1
      · exact .inl (.inl ⟨z, ⟨h0, h1⟩, rfl⟩)
      · exact .inr ⟨z, h1, rfl⟩
    · exact .inl (.inr ⟨z, h0.symm, rfl⟩)

theorem cont_lid (hc : Closes I J Φ Φc) (mJ : 0 < J.modulus) : ContinuousOn (read Φc) (lid J) := by
  rw [lid_eq J mJ]
  exact Root79Line2.cont_read hc

/-- **Curves of `J` with the same reading are equal.** -/
theorem lift_eq (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {X Y : Curve} (hX : X.trace ⊆ lid J) (hY : Y.trace ⊆ lid J)
    (hi : InjOn (fun t => read Φc (X.run t)) (Icc 0 1)) (thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, Y.run r ∉ J.base)
    (hYs : Y.Simple) (e : X.map (read Φc) = Y.map (read Φc)) : X = Y := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have hf := cont_lid hc mJ
  have mX : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ lid J := fun t ht => hX ⟨t, ht, rfl⟩
  have mY : ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ∈ lid J := fun t ht => hY ⟨t, ht, rfl⟩
  have cX : ContinuousOn (fun t => read Φc (X.run t)) (Icc 0 1) := hf.comp (run_cont X).continuousOn mX
  have cY : ContinuousOn (fun t => read Φc (Y.run t)) (Icc 0 1) := hf.comp (run_cont Y).continuousOn mY
  have hXs : X.Simple := fun a ha b hb h => hi ha hb (congrArg (read Φc) h)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cX
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked cY
  have e' : Curve.ofFun (fun t => read Φc (X.run t)) = Curve.ofFun fun t => read Φc (Y.run t) := e
  -- each point of `Y` is a point of `X` at the same time of the common image
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, X.run u = Y.run v ∧ φ u = ψ v := by
    have dense : ∀ v ∈ Icc (0 : ℝ) 1, Y.run v ∉ J.base → ∃ u ∈ Icc (0 : ℝ) 1, X.run u = Y.run v ∧ φ u = ψ v := fun v hv hb => by
      obtain ⟨u, hu, h⟩ := hφ.surj (hψ.maps hv)
      refine ⟨u, hu, read_inj g hc (mX u hu) (mY v hv) hb ?_, h⟩
      have h1 := hφ.run u hu
      rw [h, e', hψ.run v hv] at h1
      exact h1.symm
    set S : Set ℝ := {v ∈ Icc (0 : ℝ) 1 | ∃ u ∈ Icc (0 : ℝ) 1, X.run u = Y.run v ∧ φ u = ψ v} with hS
    have hcl : IsClosed S := by
      have h2 : S = Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z : ℝ × ℝ | X.run z.1 = Y.run z.2 ∧ φ z.1 = ψ z.2}) := by
        ext v
        constructor
        · rintro ⟨hv, u, hu, h⟩; exact ⟨(u, v), ⟨⟨hu, hv⟩, h⟩, rfl⟩
        · rintro ⟨⟨u, v'⟩, ⟨⟨hu, hv⟩, h⟩, rfl⟩; exact ⟨hv, u, hu, h⟩
      rw [h2]
      refine (IsCompact.image ?_ continuous_snd).isClosed
      have K : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      have c1 : IsClosed {z : ℝ × ℝ | X.run z.1 = Y.run z.2} :=
        isClosed_eq ((run_cont X).comp continuous_fst) ((run_cont Y).comp continuous_snd)
      have c2 : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z : ℝ × ℝ | φ z.1 = ψ z.2}) := by
        have c3 : ContinuousOn (fun z : ℝ × ℝ => φ z.1 - ψ z.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
          (hφ.toClk.cont.comp continuousOn_fst fun z hz => hz.1).sub (hψ.toClk.cont.comp continuousOn_snd fun z hz => hz.2)
        have := c3.preimage_isClosed_of_isClosed K.isClosed (isClosed_singleton (x := (0 : ℝ)))
        convert this using 2
        ext z; simp [sub_eq_zero]
      have := K.of_isClosed_subset (c2.inter c1) fun z hz => hz.1.1
      convert this using 1
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    intro v hv
    have : v ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases hv.2.lt_or_eq with h1 | h1
      · obtain ⟨r, hr, hb⟩ := thin v (min 1 (v + ε)) hv.1 (lt_min h1 (by linarith)) (min_le_left _ _)
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
        refine ⟨r, ⟨hr1, dense r hr1 hb⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr.1)]
        linarith [hr.2.trans_le (min_le_right _ _)]
      · subst h1
        obtain ⟨r, hr, hb⟩ := thin (max 0 (1 - ε)) 1 (le_max_left _ _) (max_lt one_pos (by linarith)) le_rfl
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
        refine ⟨r, ⟨hr1, dense r hr1 hb⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.2)]
        linarith [(le_max_right _ _).trans_lt hr.1]
    rw [hcl.closure_eq] at this
    exact this.2
  have φi : InjOn φ (Icc 0 1) := by
    refine (hφ.strict fun a b ha hab hb => ⟨b, right_mem_Icc.2 hab.le, fun h => ?_⟩).injOn
    exact hab.ne' (hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)
  have fix : ∀ v ∈ Icc (0 : ℝ) 1, φ v = ψ v → X.run v = Y.run v := fun v hv h => by
    obtain ⟨u, hu, h1, h2⟩ := key v hv
    rw [← h1, φi hu hv (h2.trans h.symm)]
  have e0 : X.run 0 = Y.run 0 := fix 0 i0 (by rw [hφ.toClk.zero, hψ.toClk.zero])
  have e1 : X.run 1 = Y.run 1 := fix 1 i1 (by rw [hφ.toClk.one, hψ.toClk.one])
  have h1 := Root79Back.eq_piece hYs (run_cont X).continuousOn hXs (v := 1) ⟨one_pos, le_rfl⟩ e0.symm e1.symm (by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, h1, -⟩ := key v hv
    exact ⟨u, hu, h1⟩)
  rw [h1]
  simp only [one_mul]
  exact (N62_7Fin.ofFun_run X).symm

/-- **A piece of a curve of `J` is read as a piece of the curve of `I`.** `θ` gives the times. -/
theorem part_read (hc : Closes I J Φ Φc) (mJ : 0 < J.modulus) {X G : Curve} (hX : X.trace ⊆ lid J) {θ : ℝ → ℝ} {T₀ : ℝ} (hθ : Up θ T₀ 1)
    (e : ∀ u ∈ Icc (0 : ℝ) 1, read Φc (X.run u) = G.run (θ u)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hs : θ a < θ b) :
    (X.part a b).map (read Φc) = G.part (θ a) (θ b) := by
  have hf := cont_lid hc mJ
  have am : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have ab0 : a ∈ Icc a b := left_mem_Icc.2 hab
  have ab1 : b ∈ Icc a b := right_mem_Icc.2 hab
  have hab' : a < b := lt_of_le_of_ne hab fun h => hs.ne (congrArg θ h)
  have d : 0 < θ b - θ a := sub_pos.2 hs
  have Fc : ContinuousOn (fun s => X.run (a + (b - a) * s)) (Icc 0 1) := ((run_cont X).comp (by fun_prop)).continuousOn
  have gc : ContinuousOn (fun s => read Φc (X.run (a + (b - a) * s))) (Icc 0 1) :=
    hf.comp Fc fun s hs => hX ⟨_, sub (am s hs), rfl⟩
  show (Curve.ofFun fun s => X.run (a + (b - a) * s)).map (read Φc) = _
  rw [N62_7Fin.map_ofFun Fc gc]
  have clk : N62_7Fin.Clk fun s => (θ (a + (b - a) * s) - θ a) / (θ b - θ a) := by
    refine ⟨fun u hu v hv h => ?_, fun u hu => ?_, fun y hy => ?_⟩
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (hθ.mono (sub (am u hu)) (sub (am v hv)) (by nlinarith)) _) d.le
    · have m := am u hu
      exact ⟨div_nonneg (sub_nonneg.2 (hθ.mono (sub ab0) (sub m) m.1)) d.le,
        (div_le_one d).2 (sub_le_sub_right (hθ.mono (sub m) (sub ab1) m.2) _)⟩
    · have hy1 : θ a + (θ b - θ a) * y ∈ Icc T₀ 1 :=
        ⟨(hθ.maps (sub ab0)).1.trans (by nlinarith [hy.1]), le_trans (by nlinarith [hy.2]) (hθ.maps (sub ab1)).2⟩
      obtain ⟨u, hu, h⟩ := hθ.surj hy1
      -- clip the time to `[a,b]`
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Icc a b, θ x = θ a + (θ b - θ a) * y := by
        rcases le_total u a with h2 | h2
        · refine ⟨a, ab0, le_antisymm (by nlinarith [hy.1]) ?_⟩
          rw [← h]; exact hθ.mono hu (sub ab0) h2
        rcases le_total u b with h3 | h3
        · exact ⟨u, ⟨h2, h3⟩, h⟩
        · refine ⟨b, ab1, le_antisymm ?_ (by nlinarith [hy.2])⟩
          rw [← h]; exact hθ.mono (sub ab1) hu h3
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hab), (div_le_one (sub_pos.2 hab')).2 (by linarith [hx.2])⟩, ?_⟩
      show (θ (a + (b - a) * ((x - a) / (b - a))) - θ a) / (θ b - θ a) = y
      rw [mul_div_cancel₀ _ (sub_pos.2 hab').ne', add_sub_cancel, hx', add_sub_cancel_left, mul_div_cancel_left₀ _ d.ne']
  refine N62_7Fin.ofFun_reparam (g := fun s => G.run (θ a + (θ b - θ a) * s)) ((run_cont G).comp (by fun_prop)).continuousOn clk fun u hu => ?_
  show G.run (θ a + (θ b - θ a) * ((θ (a + (b - a) * u) - θ a) / (θ b - θ a))) = _
  rw [mul_div_cancel₀ _ d.ne', add_sub_cancel, ← e _ (sub (am u hu))]

end IGBlueprint.Lib.N79_1Dlv
