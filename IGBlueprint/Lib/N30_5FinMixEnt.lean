import IGBlueprint.Lib.N30_5FinMixCmp

/-!
# Node 30.5, `RelMixed`: the entries of the records are read from the codes

`cE`: the entry of a finite request, from the code of the near stages and the time. `fE`: the entry of a complete request.
`eX`: the entries of the mixed run, `qE`: those of the replay run. `iX`: the index of a request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_3FinTd

variable {n m : ℕ} {d : Survey n}

/-! ### Single entries -/

/-- The entry of a request with a finite time. -/
def cE (d : Survey n) (v : Cod n) (l : Fin n) (t : ℝ) : Entry n :=
  ct d.b.U d.z (t, (l, .seed, false, fun a => rayDecode (v l a)))

/-- The entry of a complete request. -/
def fE (c : Cod n) (l : Fin n) : Entry n := (l, .full, false, fun a => rayDecode (c l a))

/-- The entry of a seed. -/
def sE (l : Fin n) : Entry n := (l, .seed, false, default)

theorem measurable_cE (l : Fin n) : Measurable fun p : Cod n × ℝ => cE d p.1 l p.2 :=
  (measurable_ct _ _).comp (measurable_snd.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun a => measurable_rayDecode.comp ((measurable_cod l a).comp measurable_fst))))))

theorem measurable_fE (l : Fin n) : Measurable fun c : Cod n => fE c l :=
  measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_pi_iff.2 fun a => measurable_rayDecode.comp (measurable_cod l a))))

section Point

variable {g : Fin n → Ray} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i))
include hg

theorem dec_nc (k : ℕ) (l : Fin n) (a : ℕ) : rayDecode (nc k g l a) = g l (min a k) :=
  rayDecode_rayCode ((hg l).adm _).good

theorem cE_eq {k : ℕ} {l : Fin n} {t : ℝ} (ht : t ≤ et d g l k) (b : Bool) :
    cE d (nc k g) l t = rep1 d.b.U d.z g .geometric 0 ⟨l, .cut t, b⟩ := by
  rw [rep1_geo_ref 0 0 ⟨l, .cut t, b⟩, geo_rep1 hg 0 ⟨l, .cut t, b⟩ .geometric]
  show geo d.b.U d.z (_, false) = geo d.b.U d.z (_, false)
  refine congrArg (fun e => geo d.b.U d.z (e, false)) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  show (fun a => N27_3K2.absR (t, rayDecode (nc k g l a))) = fun a => ((g l a).absolute t).addIndex (-0)
  funext a
  rw [dec_nc hg, N27_3K2.absR_eq (r := (t, g l (min a k))) ((hg l).adm _).good, neg_zero, addIndex_zero']
  show (g l (min a k)).absolute t = _
  rw [← abs_et (hg l) a k]
  exact absolute_absolute _ ht

theorem fE_eq {L : Finset (Fin n)} {l : Fin n} (hl : l ∈ L) (b : Bool) :
    fE (cc d L g) l = rep1 d.b.U d.z g .geometric 0 ⟨l, .full, b⟩ := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_)))
  exact dec_cc (γ := fun _ : Unit => g) (x := ()) hg hl a

omit hg in
theorem sE_eq (l : Fin n) (b : Bool) : sE l = rep1 d.b.U d.z g .geometric 0 ⟨l, .seed, b⟩ := by
  simp [sE, rep1, Request.shows]

/-- The exit number `k` is read from the near stages. -/
theorem exC_nc (k : ℕ) (l : Fin n) : exC d l k (nc k g l k) = et d g l k := by
  unfold exC
  rw [dec_nc hg, min_self]
  exact onGood_eq (f := fun e => e.exitTime (exhauster (around d.b.U (d.z l)) k)) ((hg l).adm k).good

theorem exC_nc_zero (k : ℕ) (l : Fin n) : exC d l 0 (nc k g l 0) = et d g l 0 := by
  unfold exC
  rw [dec_nc hg, Nat.zero_min]
  exact onGood_eq (f := fun e => e.exitTime (exhauster (around d.b.U (d.z l)) 0)) ((hg l).adm 0).good

/-- The entry shows the exit number `k`. -/
theorem out_iff' [NeZero n] (l : Fin n) (k : ℕ) (t : ℝ) (b : Bool) : rep1 d.b.U d.z g .geometric 0 ⟨l, .cut t, b⟩ ∈
    OutE d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) k ↔ et d g l k ≤ t := by
  rw [mem_OutE hg (fun k i => ((hg i).ex.1 k).1), ex_eq_et (hg l)]

end Point

/-! ### Entries of the runs -/

variable (lab : Fin m → Fin n) (kd : Fin m → Fin 3)

/-- The entries of the replay run. -/
def qE (e : Entry n) (i : Fin m) : Entry n := if kd i = 1 then e else sE (lab i)

/-- The entries of the mixed run. -/
def eX (c : Cod n) (e : Entry n) (i : Fin m) : Entry n := if kd i = 1 then e else if kd i = 2 then fE c (lab i) else sE (lab i)

variable {lab kd}

theorem eX_qE (c : Cod n) (e : Entry n) (i : Fin m) : eX lab kd c (qE lab kd e i) i = eX lab kd c e i := by
  unfold eX qE; split_ifs <;> rfl

theorem measurable_qE (i : Fin m) : Measurable fun e : Entry n => qE lab kd e i := by
  unfold qE; split_ifs
  exacts [measurable_id, measurable_const]

theorem measurable_eX (i : Fin m) : Measurable fun p : Cod n × Entry n => eX lab kd p.1 p.2 i := by
  unfold eX; split_ifs
  exacts [measurable_snd, (measurable_fE _).comp measurable_fst, measurable_const]

variable (lab kd) in
/-- The index of a request with the time `t`, from the code of the near stages. -/
def iX (d : Survey n) (i : Fin m) (p : Cod n × ℝ) : ℤ :=
  turn ((p.1 (lab i) 0).1 (if kd i = 2 then exC d (lab i) 0 (p.1 (lab i) 0) else min p.2 (exC d (lab i) 0 (p.1 (lab i) 0))))

theorem measurable_iX (i : Fin m) : Measurable (iX lab kd d i) := by
  have h1 : Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := by
    have : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := by fun_prop
    exact this.measurable
  have h2 : Measurable fun p : Cod n × ℝ => p.1 (lab i) 0 := (measurable_cod _ _).comp measurable_fst
  have h3 := (measurable_exC (d := d) (lab i) 0).comp h2
  have h4 : Measurable fun p : Cod n × ℝ =>
      if kd i = 2 then exC d (lab i) 0 (p.1 (lab i) 0) else min p.2 (exC d (lab i) 0 (p.1 (lab i) 0)) := by
    split_ifs
    exacts [h3, measurable_snd.min h3]
  exact measurable_turn.comp (h1.comp ((measurable_fst.comp h2).prodMk h4))

section Run

variable {Ω : Type} {r : SurveyRun d m Ω} {x : Ω} {k K : ℕ} {t : Ω → Fin m → ℝ}
  (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
include hg

/-- The entries of the mixed run. -/
theorem eX_eq (H : Pat r lab kd t x) {i : Fin m} (ht : kd i = 1 → t x i ≤ et d (r.γ x) (lab i) k) :
    rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x i) =
      eX lab kd (cc d (Lf lab kd) (r.γ x)) (cE d (nc k (r.γ x)) (lab i) (t x i)) i := by
  obtain ⟨b, hb⟩ : ∃ b, r.s x i = ⟨lab i, (r.s x i).atCut, b⟩ := ⟨(r.s x i).showMark, by rw [← H.hl i]⟩
  unfold eX
  by_cases h1 : kd i = 1
  · rw [ite_eq_left h1, hb, H.cut h1]; exact (cE_eq hg (ht h1) b).symm
  · rw [ite_eq_right h1]
    by_cases h2 : kd i = 2
    · rw [ite_eq_left h2, hb, kn_full.1 ((H.hk i).trans h2)]; exact (fE_eq hg (lab_mem lab kd h2) b).symm
    · have h0 : kd i = 0 := by omega
      rw [ite_eq_right h2, hb, kn_seed.1 ((H.hk i).trans h0)]; exact (sE_eq _ b).symm

theorem Z_mix (H : Pat r lab kd t x) (ht : ∀ i, kd i = 1 → t x i ≤ et d (r.γ x) (lab i) k) : r.Z x =
    List.ofFn fun i => eX lab kd (cc d (Lf lab kd) (r.γ x)) (cE d (nc k (r.γ x)) (lab i) (t x i)) i := by
  rw [Z_eq]; exact congrArg List.ofFn (funext fun i => eX_eq hg H (ht i))

theorem iX_eq (H : Pat r lab kd t x) {i : Fin m} (hi : r.active x i) :
    (r.s x i).index d.b.U d.z (r.γ x) = iX lab kd d i (nc k (r.γ x), t x i) := by
  have h0 : (nc k (r.γ x) (lab i) 0).1 = ⟨(r.γ x (lab i) 0).U, ((hg (lab i)).adm 0).good.1⟩ := by
    ext s
    exact congrArg (fun e : PlaneRay => e.U s) (dec_nc hg k (lab i) 0)
  unfold iX Request.index RayCut.index
  simp only [exC_nc_zero hg, h0]
  rw [H.hl i]
  by_cases h2 : kd i = 2
  · rw [ite_eq_left h2, kn_full.1 ((H.hk i).trans h2)]; rfl
  · have h1 : kd i = 1 := by
      by_contra h1
      exact hi (kn_seed.1 ((H.hk i).trans (by omega)))
    rw [ite_eq_right h2, H.cut h1]; rfl

/-- The record of the replay run. -/
theorem Z_rep (ht : ∀ i, kd i = 1 → t x i ≤ et d (r.γ x) (lab i) k) : (rR (d := d) lab kd r.h r.γ K t).Z x =
    zA d (Lf lab kd) K (ac K (cc d (Lf lab kd) (r.γ x))) ++
      List.ofFn fun i => qE lab kd (cE d (nc k (r.γ x)) (lab i) (t x i)) i := by
  rw [zA_eq (h := r.h) hg, Z_eq, Z_eq, ← List.ofFn_fin_append]
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, rR_left]; rfl
  · rw [Fin.append_right, rR_right]
    unfold qE rq
    by_cases h1 : kd i = 1
    · rw [ite_eq_left h1, ite_eq_left h1]; exact (cE_eq hg (ht i h1) _).symm
    · rw [ite_eq_right h1, ite_eq_right h1]; exact (sE_eq _ _).symm

end Run

end IGBlueprint.Lib.N30_5FinMix
