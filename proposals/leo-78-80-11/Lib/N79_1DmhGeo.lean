import IGBlueprint.Lib.N79_1DlvTop

/-!
# `TowerStep` of 79.1, the curves

`Link`: `C` is the rest of the line 1 `B` of `I`, seen in the grown cut `J`. For a fixed `J` each of `B` and `C` determines the other
(`Link.same_rest`, `Link.same_line`): the reading map and the first piece of `B` are read from `J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dmh

open IGBlueprint
open IGBlueprint.Lib.N79_1Dlv (read lid read_inj lift_eq lid_eq cont_lid part_lid part_thin read_congr)
open IGBlueprint.Root79Tail (Grown Closes closedStrip)
open IGBlueprint.Lib.N79_1Dln (run_cont)
open IGBlueprint.Lib.N79_1RulMov (i0 i1)

variable {I J : AnnularCut} {A A' B B' C C' : Curve} {T T' : ℝ} {Φ Φ' Φc Φc' : ℂ → ℂ}

/-- The line is off the inner edge at a dense set of times. -/
def Thin (I : AnnularCut) (B : Curve) : Prop := ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, B.run r ∉ I.base

structure Link (I J : AnnularCut) (A B C : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ) : Prop where
  grown : Grown I J A T Φ
  closes : Closes I J Φ Φc
  pre : A.Prefix B
  rest : ∃ T₀ ∈ Ico (0 : ℝ) 1, B.part T₀ 1 = C.map (read Φc)
  simB : B.Simple
  lidB : B.trace ⊆ lid I
  thinB : Thin I B
  simC : C.Simple
  lidC : C.trace ⊆ lid J
  thinC : Thin J C
  startC : C.start = J.start false

/-- A simple image of a line of `J` is an injective reading. -/
theorem read_injOn (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {X : Curve} (hX : X.Simple) (tX : X.trace ⊆ lid J) (th : Thin J X)
    (hs : (X.map (read Φc)).Simple) : InjOn (fun t => read Φc (X.run t)) (Icc 0 1) := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have mX : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ lid J := fun t ht => tX ⟨t, ht, rfl⟩
  have cX : ContinuousOn (fun t => read Φc (X.run t)) (Icc 0 1) := (cont_lid hc mJ).comp (run_cont X).continuousOn mX
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cX
  have e : Curve.ofFun (fun t => read Φc (X.run t)) = X.map (read Φc) := rfl
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → read Φc (X.run u) ≠ read Φc (X.run v) := fun u hu v hv huv h => by
    have h1 : φ u = φ v := by
      refine hs (hφ.maps hu) (hφ.maps hv) ?_
      rw [← e, hφ.run u hu, hφ.run v hv]; exact h
    obtain ⟨r, hr, hb⟩ := th u v hu.1 huv hv.2
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    have h2 : φ u = φ r := le_antisymm (hφ.mono hu hr1 hr.1.le) (h1 ▸ hφ.mono hr1 hv hr.2.le)
    have h3 : read Φc (X.run u) = read Φc (X.run r) := by
      have a := hφ.run u hu
      have b := hφ.run r hr1
      rw [h2] at a
      exact a.symm.trans b
    exact hr.1.ne (hX hu hr1 (read_inj g hc (mX u hu) (mX r hr1) hb h3))
  intro u hu v hv h
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd h (key u hu v hv h1)
  · exact h1
  · exact absurd h.symm (key v hv u hu h1)

theorem maps_same (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (g' : Grown I J A' T' Φ') (hc' : Closes I J Φ' Φc') : EqOn (read Φc) (read Φc') (lid J) := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  exact read_congr mJ (N79_1Dlt.isRd_unique g.markI mJ (N79_1Dlt.isRd_of_closes mJ g.reads hc) (N79_1Dlt.isRd_of_closes mJ g'.reads hc'))

theorem map_start {X : Curve} {f : SphereMap} (hf : ContinuousOn f X.trace) : (X.map f).start = f X.start := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun t => f (X.run t)) (hf.comp (run_cont X).continuousOn fun t ht => ⟨t, ht, rfl⟩)
  exact hφ.start

/-- The rest starts where the driver of `J` is read. -/
theorem Link.at_rest (R : Link I J A B C T Φ Φc) {T₀ : ℝ} (e : B.part T₀ 1 = C.map (read Φc)) : B.run T₀ = read Φc (J.start false) := by
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  rw [← N31_6.start_part B T₀ 1, e, map_start ((cont_lid R.closes mJ).mono R.lidC), R.startC]

/-- **Line 1 of `J` is a function of line 1 of `I`.** -/
theorem Link.same_rest (R : Link I J A B C T Φ Φc) (R' : Link I J A' B C' T' Φ' Φc') : C = C' := by
  obtain ⟨T₀, hT, e⟩ := R.rest
  obtain ⟨T₁, hT', e'⟩ := R'.rest
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have hm := maps_same R.grown R.closes R'.grown R'.closes
  have hs : J.start false ∈ lid J := R.startC ▸ R.lidC ⟨0, i0, rfl⟩
  have h1 : T₀ = T₁ := R.simB ⟨hT.1, hT.2.le⟩ ⟨hT'.1, hT'.2.le⟩ (by rw [R.at_rest e, R'.at_rest e']; exact hm hs)
  subst h1
  have h2 : C'.map (read Φc') = C'.map (read Φc) := N79_1Dlt.map_congr' fun x hx => (hm (R'.lidC hx)).symm
  have h3 : C.map (read Φc) = C'.map (read Φc) := by rw [← e, e', h2]
  refine lift_eq R.grown R.closes R.lidC R'.lidC (read_injOn R.grown R.closes R.simC R.lidC R.thinC ?_) R'.thinC R'.simC h3
  rw [← e]
  exact N4_5B.simple_part R.simB hT.1 hT.2 le_rfl

/-- The point of the driver of `J`, seen in `I`, is the end of the growth arc. -/
theorem tip_read (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) : read Φc (J.start false) = A.run T := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have hz : ((J.driver : ℂ) * Complex.I) ∈ closedStrip J.modulus := by
    show ((J.driver : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    simp [mJ.le]
  have nb : (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hp : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [hp, ← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re, closure_Ioo mJ.ne]
    exact hz
  have h1 : Φc ((J.driver : ℂ) * Complex.I) = value (A.part 0 T).finish := tendsto_nhds_unique (Root79Tail.closes_lim hc hz) g.reads.2.2.2.1
  have hA : A.trace ⊆ lid I := fun x hx => Or.inl (g.line.2.2.2 hx)
  rw [N31_6.finish_part] at h1
  show pt (Φc ((J.driver : ℂ) * Complex.I)) = _
  rw [h1]
  exact ((N79_1Dlv.value_cont hA mI).2 T ⟨g.time.1.le, g.time.2.le⟩).symm

/-- The first piece of line 1 is the growth arc. -/
theorem Link.first_piece (R : Link I J A B C T Φ Φc) {T₀ : ℝ} (hT : T₀ ∈ Ico (0 : ℝ) 1) (e : B.part T₀ 1 = C.map (read Φc)) :
    0 < T₀ ∧ B.part 0 T₀ = A.part 0 T := by
  obtain ⟨τ, hτ, hA⟩ := R.pre
  have ht := R.grown.time
  have h1 : A.part 0 T = B.part 0 (τ * T) := by rw [← hA]; exact N1_1.part_part B hτ ⟨ht.1.le, ht.2.le⟩
  have h2 : A.run T = B.run (τ * T) := by
    rw [← N31_6.finish_part A 0 T, h1, N31_6.finish_part]
  have h3 : T₀ = τ * T := R.simB ⟨hT.1, hT.2.le⟩ ⟨mul_nonneg hτ.1 ht.1.le, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩
    (by rw [R.at_rest e, tip_read R.grown R.closes, h2])
  refine ⟨?_, by rw [h1, h3]⟩
  rw [h3]
  refine mul_pos (hτ.1.lt_of_ne fun h0 => ?_) ht.1
  have h4 : A.start = A.finish := by
    rw [← hA, N31_6.finish_part, N31_6.start_part, h0]
  exact absurd (R.grown.line.1 i0 i1 h4) zero_ne_one

theorem lift_pos (mI : 0 < I.modulus) {x : Sph} (hx : x ∈ lid I) (hb : x ∉ I.base) : 0 < (value x).re := by
  rcases hx with (⟨z, hz, rfl⟩ | h) | ⟨z, hz, rfl⟩
  · exact hz.1
  · exact absurd h hb
  · exact mI.trans_eq (hz : z.re = I.modulus).symm

/-- **The growth arc is a function of the grown cut.** -/
theorem arc_same (g : Grown I J A T Φ) (g' : Grown I J A' T' Φ') (th : Thin I (A.part 0 T)) (th' : Thin I (A'.part 0 T')) : A.part 0 T = A'.part 0 T' := by
  have hI := g.markI
  have mI : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨l1, l2, l3, -, l5, -, l7, -, l9, l10⟩ := IGBlueprint.QGrow.line_facts_g I J A T hI g.line g.time g.stub
  obtain ⟨r1, r2, r3, -, r5, -, r7, -, r9, r10⟩ := IGBlueprint.QGrow.line_facts_g I J A' T' hI g'.line g'.time g'.stub
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hM : I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) = I.stub.join ((A'.part 0 T').map (I.logPoint ∘ value)) := g.stub.symm.trans g'.stub
  have hL : 0 < N1_1.Lc (I.stub.join ((A.part 0 T).map (I.logPoint ∘ value))) := by
    have h0 : J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) := g.stub
    rw [← h0]
    obtain ⟨e, he1, he2⟩ := g.markJ.2.2.2.2.2.2.2.1
    rw [he2.1]
    exact Cut79.Lc_pos79 (Cut79.prefix_nontrivial79 he1 _)
  have hMM := Cut79.join_left_cancel79 l10 r10 hL hM
  have hB : (A.part 0 T).Simple := fun a ha b hb e => l2 ha hb (congrArg value e)
  have hB' : (A'.part 0 T').Simple := fun a ha b hb e => r2 ha hb (congrArg value e)
  have hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip I.modulus, ∀ w' : ℂ, w'.re ∈ Ico 0 I.modulus →
      I.logPoint w' = I.logPoint w → ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ := by
    intro w hw w' hw' e
    by_cases h0 : w'.re = 0
    · have h1 : I.logPoint w' ∈ I.stub.trace := sI.edge w' h0
      rw [e] at h1
      have h2 : I.stub.trace ⊆ I.fill := fun q hq h => connectedComponentIn_subset _ _ h hq
      exact absurd (h2 h1) (sI.mem w hw).2
    · exact (sI.inj w hw w' ⟨lt_of_le_of_ne hw'.1 (Ne.symm h0), hw'.2⟩).1 (congrArg value e.symm)
  have dense : ∀ {X : Curve} {S : ℝ}, X.trace ⊆ I.strip ∪ I.base → S ∈ Ioo (0 : ℝ) 1 → Thin I (X.part 0 S) →
      ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value ((X.part 0 S).run c)).re := fun {X S} tX hS h u v hu huv hv => by
    obtain ⟨r, hr, hb⟩ := h u v hu huv hv
    have h1 : (X.part 0 S).trace ⊆ lid I := (part_lid tX le_rfl hS.1.le hS.2.le).trans fun x hx => Or.inl hx
    exact ⟨r, hr.1, hr.2, lift_pos mI (h1 ⟨r, ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩, rfl⟩) hb⟩
  exact Cut79.lift_unique79 (g := I.logPoint) hB hB' l1 r1 l3 r3 l5 r5 (l7.trans r7.symm) l9 r9 hinj
    (dense g.line.2.2.2 g.time th) (dense g'.line.2.2.2 g'.time th') hMM

/-- **Line 1 of `I` is a function of the grown cut and of line 1 of it.** -/
theorem Link.same_line (R : Link I J A B C T Φ Φc) (R' : Link I J A' B' C T' Φ' Φc') : B = B' := by
  obtain ⟨T₀, hT, e⟩ := R.rest
  obtain ⟨T₁, hT', e'⟩ := R'.rest
  obtain ⟨p0, h1⟩ := R.first_piece hT e
  obtain ⟨p1, h1'⟩ := R'.first_piece hT' e'
  have hm := maps_same R.grown R.closes R'.grown R'.closes
  have h2 : C.map (read Φc) = C.map (read Φc') := N79_1Dlt.map_congr' fun x hx => hm (R.lidC hx)
  have h3 : A.part 0 T = A'.part 0 T' := arc_same R.grown R'.grown (h1 ▸ part_thin R.simB R.thinB le_rfl p0 hT.2.le)
    (h1' ▸ part_thin R'.simB R'.thinB le_rfl p1 hT'.2.le)
  rw [← N60_4Fin.part_all B, ← N60_4Fin.part_all B', ← N60_4Fin.join_adj B hT.1 hT.2.le, ← N60_4Fin.join_adj B' hT'.1 hT'.2.le, h1, h1', h3, e, e', h2]

end IGBlueprint.Lib.N79_1Dmh
