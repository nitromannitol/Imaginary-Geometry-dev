import IGBlueprint.Lib.N30_5FinMixRpl

/-!
# Node 30.5, `RelMixed`: the relative integer of the replay with resampled complete rays

`mem_BD`: the tests of the times are read from the record of the replay run. `replay_fun`: if the complete rays are replaced by
a function of their parts up to the exits number `K`, the relative integer is read from the coded record of the replay run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_3Fin

variable {n m : ℕ} {d : Survey n} (lab : Fin m → Fin n) (kd : Fin m → Fin 3)

/-! ### Components -/

/-- The records with the requests `i` and `j` in one component. -/
def Sc (d : Survey n) (k : ℕ) : Fin k → Fin k → Set (Reports n) := (scRead d k).choose

theorem measurableSet_Sc (k : ℕ) (i j : Fin k) : MeasurableSet (Sc d k i j) := (scRead d k).choose_spec.1 i j

theorem Sc_iff {k : ℕ} {Ω : Type} (ρ : SurveyRun d k Ω) (x : Ω) (h1 : d.cutsFit (ρ.γ x) (ρ.s x)) (h2 : Schedule.noFull (ρ.s x))
    (h3 : ∀ i, Rg d.p (around d.b.U (d.z i)) (ρ.γ x i)) (h4 : ∀ i, d.z i ∈ points d.b.U) (i j : Fin k) :
    ρ.sameComponent x i j ↔ ρ.Z x ∈ Sc d k i j := (scRead d k).choose_spec.2 ρ x h1 h2 h3 h4 i j

/-! ### The tests in the replay record -/

/-- The test of the time number `i` in the record of the replay run. -/
def BD [NeZero n] (d : Survey n) (k : ℕ) (D : Fin m → ℚ → Set (Reports n)) (f : Cod n → Cod n) (i : Fin m) (q : ℚ) :
    Set (Reports n) :=
  {z | entry z ((Lf lab kd).card + i) ∈ OutE d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) k ∨
    (List.ofFn fun i' : Fin m => eX lab kd (f (unz (Lf lab kd) z)) (entry z ((Lf lab kd).card + i')) i').take i ++
      [entry z ((Lf lab kd).card + i)] ∈ D i q}

variable {lab kd}

theorem measurableSet_BD [NeZero n] {k : ℕ} {D : Fin m → ℚ → Set (Reports n)} (hD : ∀ j q, MeasurableSet (D j q))
    {f : Cod n → Cod n} (hf : Measurable f) (i : Fin m) (q : ℚ) : MeasurableSet (BD lab kd d k D f i q) :=
  (measurable_entry _ (measurableSet_OutE _ _ _ _)).union (measurable_append ((measurable_take _).comp (measurable_ofFn fun i' =>
    (measurable_eX i').comp ((hf.comp measurable_unz).prodMk (measurable_entry _)))) (measurable_entry _) (hD i q))

section Point

variable {Ω : Type} {r : SurveyRun d m Ω} {x : Ω} {k K : ℕ} {t : Ω → Fin m → ℝ}
  (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
include hg

theorem mem_BD [NeZero n] (ht : ∀ i, kd i = 1 → t x i < et d (r.γ x) (lab i) k) (D : Fin m → ℚ → Set (Reports n))
    (f : Cod n → Cod n) (i : Fin m) (q : ℚ) :
    ((rR (d := d) lab kd r.h r.γ K t).Z x).take ((Lf lab kd).card + i) ++
      [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨lab i, .cut q, false⟩] ∈ BD lab kd d k D f i q ↔
    et d (r.γ x) (lab i) k ≤ q ∨ (lst lab kd d (nc k (r.γ x), f (ac K (cc d (Lf lab kd) (r.γ x)))) (t x)).take i ++
      [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨lab i, .cut q, false⟩] ∈ D i q := by
  set N := (Lf lab kd).card with hN
  set e := rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨lab i, .cut (q : ℝ), false⟩ with he
  have hZ := Z_rep (K := K) (t := t) hg fun i hi => (ht i hi).le
  have hA := zA_eq (L := Lf lab kd) (K := K) (h := r.h) hg
  have hlen : N + i ≤ ((rR (d := d) lab kd r.h r.γ K t).Z x).length := by
    rw [hZ]; simp only [zA, List.length_append, List.length_ofFn]; omega
  have h1 : ∀ i' : Fin m, entry ((rR (d := d) lab kd r.h r.γ K t).Z x) (N + i') =
      qE lab kd (cE d (nc k (r.γ x)) (lab i') (t x i')) i' := fun i' => by rw [hZ]; exact entry_right _ _ i'
  have h2 : unz (Lf lab kd) (((rR (d := d) lab kd r.h r.γ K t).Z x).take (N + i) ++ [e]) = ac K (cc d (Lf lab kd) (r.γ x)) := by
    rw [← unz_A (h := r.h) hg, ← hA]
    funext l a
    unfold unz
    by_cases hl : l ∈ Lf lab kd
    · rw [dite_eq_left hl, dite_eq_left hl, entry_lt ((nu _ hl).2.trans_le (Nat.le_add_right _ _)) hlen, hZ]
      unfold zA
      rw [entry_left, entry_ofFn]
    · rw [dite_eq_right hl, dite_eq_right hl]
  have h3 : entry (((rR (d := d) lab kd r.h r.γ K t).Z x).take (N + i) ++ [e]) (N + i) = e := entry_last hlen
  have h4 : (List.ofFn fun i' : Fin m => eX lab kd (f (ac K (cc d (Lf lab kd) (r.γ x))))
        (entry (((rR (d := d) lab kd r.h r.γ K t).Z x).take (N + i) ++ [e]) (N + i')) i').take i =
      (lst lab kd d (nc k (r.γ x), f (ac K (cc d (Lf lab kd) (r.γ x)))) (t x)).take i := by
    refine List.ext_getElem (by simp [lst]) fun i' a1 a2 => ?_
    have a3 : i' < i := by simp only [List.length_take] at a1; omega
    simp only [List.getElem_take, lst, List.getElem_ofFn]
    rw [entry_lt (by omega) hlen]
    have a4 := h1 ⟨i', a3.trans i.2⟩
    rw [show N + i' = N + ((⟨i', a3.trans i.2⟩ : Fin m) : ℕ) from rfl, a4, eX_qE]
  unfold BD
  rw [mem_ofPred_eq, h2, h3, h4]
  exact or_congr (out_iff' hg (lab i) k q false) Iff.rfl

/-- The index of a request of the replay run. -/
theorem iX_rep {i : Fin m}
    (hi : (rR (d := d) lab kd r.h r.γ K t).active x (io lab kd i)) :
    ((rR (d := d) lab kd r.h r.γ K t).s x (io lab kd i)).index d.b.U d.z (r.γ x) = iX lab kd d i (nc k (r.γ x), t x i) := by
  let r' : SurveyRun d m Ω := ⟨r.h, r.γ, fun x i =>
    ⟨lab i, if kd i = 1 then .cut (t x i) else if kd i = 2 then .full else .seed, false⟩⟩
  have H : Pat r' lab kd t x := by
    refine ⟨fun _ => rfl, fun j => ?_, fun j hj => ?_⟩
    · show kn (if kd j = 1 then .cut (t x j) else if kd j = 2 then .full else .seed) = kd j
      by_cases h1 : kd j = 1
      · rw [ite_eq_left h1, h1]; rfl
      · by_cases h2 : kd j = 2
        · rw [ite_eq_right h1, ite_eq_left h2, h2]; rfl
        · rw [ite_eq_right h1, ite_eq_right h2]; show (0 : Fin 3) = _; omega
    · show tcv (if kd j = 1 then .cut (t x j) else if kd j = 2 then .full else .seed) = _
      rw [ite_eq_left hj]; rfl
  rw [← iX_eq (r := r') hg H ((H.act i).1 hi)]
  by_cases h2 : kd i = 2
  · have h1 : kd i ≠ 1 := by rw [h2]; decide
    rw [rR_full h2, ix_cut hg]
    show _ = Request.index ⟨lab i, if kd i = 1 then .cut (t x i) else if kd i = 2 then .full else .seed, false⟩ _ _ _
    rw [ite_eq_right h1, ite_eq_left h2]; rfl
  · rw [rR_fin h2]
    show Request.index ⟨lab i, if kd i = 1 then .cut (t x i) else .seed, false⟩ _ _ _ =
      Request.index ⟨lab i, if kd i = 1 then .cut (t x i) else if kd i = 2 then .full else .seed, false⟩ _ _ _
    rw [ite_eq_right h2]

omit hg in
theorem rR_reg (ht : ∀ i, kd i = 1 → t x i < et d (r.γ x) (lab i) k) :
    d.cutsFit ((rR (d := d) lab kd r.h r.γ K t).γ x) ((rR (d := d) lab kd r.h r.γ K t).s x) ∧
      Schedule.noFull ((rR (d := d) lab kd r.h r.γ K t).s x) := by
  constructor
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [rR_left]; exact ⟨K, le_rfl⟩
    · rw [rR_right]
      show (if kd i = 1 then RayCut.cut (t x i) else .seed).valid _ _
      split_ifs with h
      exacts [⟨k, (ht i h).le⟩, trivial]
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [rR_left]; simp
    · rw [rR_right]
      show (if kd i = 1 then RayCut.cut (t x i) else .seed) ≠ .full
      split_ifs <;> simp

end Point

/-- What is observed after the resampling: the first part, the near stages and the new complete rays. -/
def qX {Ω : Type} (r : SurveyRun d m Ω) (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k K : ℕ) (f : Cod n → Cod n) (x : Ω) :
    Cod n × Cod n × Cod n :=
  (ac K (cc d (Lf lab kd) (r.γ x)), nc k (r.γ x), f (ac K (cc d (Lf lab kd) (r.γ x))))

/-- **The relative integer of the replay is read from its record.** -/
theorem replay_fun [NeZero n] (ho : d.ordinary) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}
    (hs : d.samples P r.h r.γ) (k K : ℕ) {D : Fin m → ℚ → Set (Reports n)} (hD : ∀ j q, MeasurableSet (D j q))
    (T : Fin m → Cod n × Cod n → ℝ) (i₀ j₀ : Fin m) {f : Cod n → Cod n} (hf : Measurable f) :
    ∃ F : Cod n × (Fin m → ℝ × (ℕ → RayPath)) → ℤ, Measurable F ∧ ∀ᵐ x ∂P,
      qX r lab kd k K f x ∈ GD lab kd d k K D T (Sc d _ (io lab kd i₀) (io lab kd j₀)) →
        F (rhoD lab kd d T (qX r lab kd k K f x)) = delD lab kd d T i₀ j₀ (qX r lab kd k K f x) := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  set S := Sc d _ (io lab kd i₀) (io lab kd j₀) with hS
  let t : Ω → Fin m → ℝ := fun x i => T i (qX r lab kd k K f x).2
  let R := rR (d := d) lab kd r.h r.γ K t
  let E : Set Ω := {x | qX r lab kd k K f x ∈ GD lab kd d k K D T S}
  have hE : ∀ {x}, (∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) → x ∈ E →
      ∀ i, kd i = 1 → t x i < et d (r.γ x) (lab i) k := fun {x} hg hx i hi => by
    have := (hx.1 i hi).1
    rwa [show (qX r lab kd k K f x).2.1 = nc k (r.γ x) from rfl, exC_nc hg] at this
  -- the first requests
  have hcut : cutRun R (Nat.le_add_right _ m) = rA (d := d) (Lf lab kd) r.h r.γ K := by
    refine congrArg (SurveyRun.mk r.h r.γ) (funext fun x => funext fun i => ?_)
    exact rR_left (r := r) (t := t) i
  have hgeo : Geo P (cutRun R (Nat.le_add_right _ m)) := by rw [hcut]; exact geo_A hs
  -- the tests
  have htest : ∀ j : Fin ((Lf lab kd).card + m), (Lf lab kd).card ≤ j → TestAt P R E j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, j = Fin.natAdd _ i := ⟨⟨j - (Lf lab kd).card, by omega⟩, Fin.ext (by simp; omega)⟩
    refine ⟨lab i, decide (kd i ≠ 1), ?_, fun q => ?_⟩
    · filter_upwards [hrg] with x hg hx
      have h1 := rR_reg (r := r) (K := K) (hE hg hx)
      have h2 := h1.1 (Fin.natAdd _ i)
      refine ⟨by rw [show R.s x _ = _ from rR_right i]; rfl, ?_, h1.2 _, ?_⟩
      · rw [show R.s x _ = _ from rR_right i]
        by_cases h : kd i = 1 <;> simp [rq, h]
      · have h3 : (R.s x (Fin.natAdd _ i)).label = lab i := by rw [show R.s x _ = _ from rR_right i]; rfl
        have h2 : (R.s x (Fin.natAdd _ i)).atCut.valid (around d.b.U (d.z (R.s x (Fin.natAdd _ i)).label))
          (r.γ x (R.s x (Fin.natAdd _ i)).label) := h2
        rwa [h3] at h2
    · refine ⟨BD lab kd d k D f i q, measurableSet_BD hD hf i q, ?_⟩
      filter_upwards [hrg] with x hg hx hc
      have hi : kd i = 1 := by
        by_contra h
        refine hc ?_
        rw [show R.s x _ = _ from rR_right i]; simp [rq, h]
      have h1 := hE hg hx
      have h2 : tcv (R.s x (Fin.natAdd _ i)).atCut = t x i := by
        rw [show R.s x _ = _ from rR_right i]; simp [rq, hi, tcv]
      rw [h2]
      refine Iff.trans ?_ (mem_BD (K := K) hg h1 D f i q).symm
      refine Iff.trans ((hx.1 i hi).2 q).symm ?_
      have h3 : exC d (lab i) k ((qX r lab kd k K f x).2.1 (lab i) k) = et d (r.γ x) (lab i) k := exC_nc hg k _
      unfold SjD
      rw [mem_ofPred_eq, h3]
      by_cases hq : et d (r.γ x) (lab i) k ≤ q
      · exact iff_of_true (Or.inl hq) (Or.inl hq)
      · rw [← cE_eq hg (not_le.1 hq).le false]; rfl
  obtain ⟨F, hF, hFe⟩ := rep d ho (Nat.le_add_right _ m) P R E hgeo htest
  have hsing : MeasurableSingletonClass (Option ℤ) := ⟨fun o => by
    rcases o with _ | c
    · exact N2_3.measurableSet_none_opt
    · exact MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨{c}, measurableSet_singleton c, image_singleton.symm⟩)⟩
  refine ⟨fun w => (F (rRec lab kd d K w.1 fun i => wD (lab i) (w.2 i)) (io lab kd i₀) (io lab kd j₀)).getD 0, ?_, ?_⟩
  · refine (measurable_of_countable fun o : Option ℤ => o.getD 0).comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      (hF.comp (measurable_rRec lab kd measurable_fst fun i => ?_))))
    exact (measurable_wD (lab i)).comp ((measurable_pi_apply i).comp measurable_snd)
  · filter_upwards [hrg, hFe] with x hg h1 hx
    have ht := hE hg hx
    have hZ : R.Z x = rRec lab kd d K (qX r lab kd k K f x).1 fun i => cE d (nc k (r.γ x)) (lab i) (t x i) :=
      Z_rep hg fun i hi => (ht i hi).le
    have e1 : (rRec lab kd d K (rhoD lab kd d T (qX r lab kd k K f x)).1 fun i =>
        wD (lab i) ((rhoD lab kd d T (qX r lab kd k K f x)).2 i)) = R.Z x := by
      rw [hZ]
      refine congrArg (fun e => zA d (Lf lab kd) K _ ++ List.ofFn e) (funext fun i => ?_)
      unfold qE
      by_cases hi : kd i = 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        show wD (lab i) (if kd i = 1 then wC (cE d (nc k (r.γ x)) (lab i) (t x i)) else default) = _
        rw [ite_eq_left hi, cE_eq hg (ht i hi).le false, wD_wC hg]
        exact (cE_eq hg (ht i hi).le false).symm
      · rw [ite_eq_right hi, ite_eq_right hi]
    have h2 := rR_reg (r := r) (K := K) ht
    have h3 : R.sameComponent x (io lab kd i₀) (io lab kd j₀) :=
      (Sc_iff R x h2.1 h2.2 hg hz _ _).2 (by rw [hZ]; exact hx.2)
    show (F (rRec lab kd d K (rhoD lab kd d T (qX r lab kd k K f x)).1 fun i =>
        wD (lab i) ((rhoD lab kd d T (qX r lab kd k K f x)).2 i)) (io lab kd i₀) (io lab kd j₀)).getD 0 = _
    rw [e1, h1 hx]
    unfold N30_5FinHel.rel
    rw [ite_eq_left h3, N30_5FinHel.J_diff h3.1 h3.2.1]
    show _ - _ = _
    rw [show Request.index _ d.b.U d.z (R.γ x) = _ from iX_rep hg h3.1, show Request.index _ d.b.U d.z (R.γ x) = _ from
      iX_rep hg h3.2.1]
    rfl

end IGBlueprint.Lib.N30_5FinMix
