import IGBlueprint.Lib.N27_1_ReadFormulas
import IGBlueprint.Lib.N27_1_StrictTest
import IGBlueprint.Lib.N27_1_ClockReader
import IGBlueprint.Lib.N27_1_AngleReader
import IGBlueprint.Lib.N27_1_StageOrder

/-! Node 27.1, piece 13h: the trial predicate on the joint space has an analytic graph. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
open ReadFormulas
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ} {j n : ℕ}

theorem usable_of_regular {U : Window} {z : ℂ} {v : Ray} (h : Transfer.regular U z v) :
    WallReadout.usable (around U z) v := by
  obtain ⟨he, hc, hr, hat, hlog⟩ := h
  exact ⟨hlog, hr, fun m => StageOrder he hc hr m, hat⟩

/-- The positions read by a clock reader, around `z`. -/
def readPos (R : WallReadout.Reader) (z : ℂ) (v : Ray) (t : ℝ) : ℂ :=
  Complex.exp (R.Z (v, t)) + z

theorem sees_ray {U : Window} {z : ℂ} {v : Ray} (h : Transfer.regular U z v)
    {R : WallReadout.Reader} {A : WallReadout.Ang} (hR : WallReadout.correct (around U z) R)
    (hA : WallReadout.angles (around U z) A) (k θ : ℝ) :
    Sees (Passage.ray U z v k θ) z (R.T v) (readPos R z v) (fun s t => A (v, s, t)) := by
  have hu := usable_of_regular h
  obtain ⟨hT, hZ⟩ := hR.2.2 v hu
  have hI : (Passage.ray U z v k θ).I = {t | Ray.live (around U z) v t} := rfl
  have hpos : (Passage.ray U z v k θ).pos =
      fun t => Complex.exp (Ray.logPath (around U z) v t) + z := by
    funext t
    show Complex.exp (deck 0 (Ray.logPath (around U z) v t)) + z = _
    simp [deck]
  have hdeck : deck 0 ∘ Ray.logPath (around U z) v = Ray.logPath (around U z) v := by
    funext t
    simp [deck]
  have harg : (Passage.ray U z v k θ).arg = fun s t =>
      logSecants {t | Ray.live (around U z) v t} (Ray.logPath (around U z) v) s t +
        expTurn (Ray.logPath (around U z) v s) (Ray.logPath (around U z) v t) := by
    funext s t
    show logSecants {t | Ray.live (around U z) v t} (deck 0 ∘ Ray.logPath (around U z) v) s t +
      expTurn (deck 0 (Ray.logPath (around U z) v s)) (deck 0 (Ray.logPath (around U z) v t)) = _
    rw [hdeck]
    simp [deck]
  refine ⟨fun t => ?_, (ArcSample hu.1 k θ).1, fun t ht => ?_, fun s t hst ht => ?_⟩
  · rw [hI, hT]; rfl
  · rw [hI] at ht
    rw [hpos]
    unfold readPos
    rw [hZ t ht]
  · rw [hI] at ht
    rw [harg]
    exact (hA.2 v hu s t hst ht).symm

/-- The data of a trial: two times, a chart number and two turn numbers. -/
abbrev Par := ℝ × ℝ × Noise × ℤ × ℤ

/-- The countable form of the trial test, for the incoming label `i`. -/
def trialF (d : Exp Ω) (k : ℝ) (j n : ℕ) (F : Noise → Flattening)
    (R₀ R : WallReadout.Reader) (A₀ A : WallReadout.Ang) (i : ℕ) (x : Joint × Par) : Prop :=
  let v := x.1.2.1
  let w := x.1.2.2
  let T := x.1.1.1.1
  let c := x.1.1.2.2.1
  let s := x.2.1
  let t := x.2.2.1
  let f := F x.2.2.2.1
  let m := x.2.2.2.2.1
  let l := x.2.2.2.2.2
  let P := readPos R₀ (d.z 0) v
  let Q := readPos R (d.z i) w
  x.1.1.2.2.2 n = i ∧ (∃ e, T ≤ R₀.T v e) ∧ s < T ∧ IsoF P T s ∧ (∃ e, t ≤ R.T w e) ∧
    FreshF Q t ∧ P s = Q t ∧ DisjF P Q T t ∧ SubF Q t (P c) (1 / ((j : ℝ) + 1)) ∧
    StraightF f P T s ∧ PosF f d.e Q t ∧
    BranchAF f P (fun a b => A₀ (v, a, b)) T s (fullTurn * m) ∧
    BranchBF f d.e Q (fun a b => A (w, a, b)) t (fullTurn * l) ∧
    ((l - m : ℤ) : ℝ) * period k = 0 ∧ AvoidF P Q T t

section Measurability
variable {F : Noise → Flattening} {R₀ R : WallReadout.Reader} {A₀ A : WallReadout.Ang}

theorem measurable_trialF (hf : flatFamily F) (hZ₀ : Measurable R₀.Z) (hZ : Measurable R.Z)
    (hT₀ : Measurable R₀.T) (hT : Measurable R.T) (hA₀ : Measurable A₀) (hA : Measurable A)
    (i : ℕ) : Measurable (trialF d k j n F R₀ R A₀ A i) := by
  have hv : Measurable fun x : Joint × Par => x.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable fun x : Joint × Par => x.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hrc : Measurable fun x : Joint × Par => x.1.1 := measurable_fst.comp measurable_fst
  have hTT : Measurable fun x : Joint × Par => x.1.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp hrc)
  have hc : Measurable fun x : Joint × Par => x.1.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hrc))
  have hlab : Measurable fun x : Joint × Par => x.1.1.2.2.2 n :=
    (measurable_pi_apply n).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hrc)))
  have hs : Measurable fun x : Joint × Par => x.2.1 := measurable_fst.comp measurable_snd
  have ht : Measurable fun x : Joint × Par => x.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hu : Measurable fun x : Joint × Par => x.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm : Measurable fun x : Joint × Par => x.2.2.2.2.1 :=
    measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hl : Measurable fun x : Joint × Par => x.2.2.2.2.2 :=
    measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hP : Reads fun x : Joint × Par => readPos R₀ (d.z 0) x.1.2.1 := fun τ hτ =>
    (Complex.measurable_exp.comp (hZ₀.comp (hv.prodMk hτ))).add_const _
  have hQ : Reads fun x : Joint × Par => readPos R (d.z i) x.1.2.2 := fun τ hτ =>
    (Complex.measurable_exp.comp (hZ.comp (hw.prodMk hτ))).add_const _
  have hAa : Reads₂ fun (x : Joint × Par) a b => A₀ (x.1.2.1, a, b) := fun σ τ hσ hτ =>
    hA₀.comp (hv.prodMk (hσ.prodMk hτ))
  have hAb : Reads₂ fun (x : Joint × Par) a b => A (x.1.2.2, a, b) := fun σ τ hσ hτ =>
    hA.comp (hw.prodMk (hσ.prodMk hτ))
  have hF : ∀ g : Joint × Par → ℂ, Measurable g →
      Measurable fun x => (F x.2.2.2.1).F (g x) := fun g hg => hf.1.comp (hu.prodMk hg)
  have hL : ∀ g h : Joint × Par → ℂ, Measurable g → Measurable h →
      Measurable fun x => (F x.2.2.2.1).L (g x) (h x) := fun g h hg hh =>
    hf.2.1.comp (hu.prodMk (hg.prodMk hh))
  have hlive (T : Ray → ℕ → ℝ) (hT : Measurable T) (y : Joint × Par → Ray) (hy : Measurable y)
      (τ : Joint × Par → ℝ) (hτ : Measurable τ) : Measurable fun x => ∃ e, τ x ≤ T (y x) e :=
    Measurable.exists fun e => meas_le hτ ((measurable_pi_apply e).comp (hT.comp hy))
  have hcast (g : Joint × Par → ℤ) (hg : Measurable g) :
      Measurable fun x => ((g x : ℤ) : ℝ) := (measurable_of_countable _).comp hg
  unfold trialF
  refine (measurableSet_setOfPred.1 (hlab (measurableSet_singleton i))).and ?_
  refine (hlive _ hT₀ _ hv _ hTT).and ((meas_lt hs hTT).and ((meas_IsoF hP hTT hs).and ?_))
  refine (hlive _ hT _ hw _ ht).and ((meas_FreshF hQ ht).and ?_)
  refine (meas_eqC (hP _ hs) (hQ _ ht)).and ((meas_DisjF hP hQ hTT ht).and ?_)
  refine (meas_SubF hQ ht (hP _ hc) _).and ((meas_StraightF hF hP hTT hs).and ?_)
  refine (meas_PosF hF d.e hQ ht).and ?_
  refine (meas_BranchAF hL hP hAa hTT hs (measurable_const.mul (hcast _ hm))).and ?_
  refine (meas_BranchBF hF hL d.e hQ hAb ht (measurable_const.mul (hcast _ hl))).and ?_
  exact (meas_eq ((hcast _ (hl.sub hm)).mul measurable_const) measurable_const).and
    (meas_AvoidF hP hQ hTT ht)

end Measurability

/-- On a good point the countable form is the trial test. -/
theorem trialF_iff {u : Joint} (ho : ok d n u) (hc : centered d u) {F : Noise → Flattening}
    (hf : flatFamily F) {R₀ R : WallReadout.Reader} {A₀ A : WallReadout.Ang}
    (hR₀ : WallReadout.correct (around d.b.U (d.z 0)) R₀)
    (hA₀ : WallReadout.angles (around d.b.U (d.z 0)) A₀)
    (hR : WallReadout.correct (around d.b.U (d.z (u.1.2.2.2 n))) R)
    (hA : WallReadout.angles (around d.b.U (d.z (u.1.2.2.2 n))) A) (p : Par) :
    trialF d k j n F R₀ R A₀ A (u.1.2.2.2 n) (u, p) ↔
      test d k j n u p.1 p.2.1 (F p.2.2.1) p.2.2.2.1 p.2.2.2.2 := by
  obtain ⟨s, t, w, m, l⟩ := p
  obtain ⟨hreg₀, hTlive, hreg⟩ := ho
  have ha := sees_ray hreg₀ hR₀ hA₀ k d.θ
  have hb := sees_ray hreg hR hA k d.θ
  unfold trialF test
  dsimp only
  set a := Passage.ray d.b.U (d.z 0) u.2.1 k d.θ with hadef
  set b := Passage.ray d.b.U (d.z (u.1.2.2.2 n)) u.2.2 k d.θ with hbdef
  set T := u.1.1.1
  set f := F w with hfdef
  have hpl : PairLift univ f.F f.L := hf.2.2.1 w
  have hTa : T ∈ a.I := hTlive
  have hca : u.1.2.2.1 ∈ a.I := hc
  have hoff : b.offset - a.offset = 0 := sub_self _
  have hTm : ∃ e, T ≤ R₀.T u.2.1 e := (ha.live T).1 hTa
  unfold Passage.firstAt
  rw [hoff, zero_add, eq_comm (a := (0 : ℝ))]
  simp only [true_and, and_assoc]
  constructor
  · rintro ⟨-, hsT, hiso, htm, hfresh, hPQ, hdisj, hsub, hstr, hpos, hbrA, hbrB, hper, hav⟩
    have htb : t ∈ b.I := (hb.live t).2 htm
    have hsa : s ∈ a.I := ha.Iic_sub hTa hsT.le
    have hposb := (pos_iff hb f d.e htb).2 hpos
    refine ⟨hTa, hsT, (iso_iff ha hTa hsT).2 hiso, (fresh_iff hb htb).2 hfresh, ?_,
      (disj_iff ha hb hTa htb).2 hdisj, ?_, (straight_iff ha hpl hTa hsT).2 hstr, hposb,
      ⟨(branchA_iff ha hpl hTa hsT _).2 hbrA,
        (branchB_iff hb hpl d.e htb hposb _).2 hbrB⟩, hper, (avoid_iff ha hb hTa htb).2 hav⟩
    · rw [ha.pos s hsa, hb.pos t htb]; exact hPQ
    · rw [ha.pos _ hca]
      exact (sub_iff hb htb (by positivity)).2 hsub
  · rintro ⟨-, hsT, hiso, hfresh, hPQ, hdisj, hsub, hstr, hposb, ⟨hbrA, hbrB⟩, hper, hav⟩
    have htb : t ∈ b.I := hfresh.2.1.1
    have hsa : s ∈ a.I := ha.Iic_sub hTa hsT.le
    refine ⟨hTm, hsT, (iso_iff ha hTa hsT).1 hiso, (hb.live t).1 htb,
      (fresh_iff hb htb).1 hfresh, ?_, (disj_iff ha hb hTa htb).1 hdisj, ?_,
      (straight_iff ha hpl hTa hsT).1 hstr, (pos_iff hb f d.e htb).1 hposb,
      (branchA_iff ha hpl hTa hsT _).1 hbrA, (branchB_iff hb hpl d.e htb hposb _).1 hbrB, hper,
      (avoid_iff ha hb hTa htb).1 hav⟩
    · rw [← ha.pos s hsa, ← hb.pos t htb]; exact hPQ
    · rw [← ha.pos _ hca]
      exact (sub_iff hb htb (by positivity)).1 hsub

/-- A chart of the countable family can replace an arbitrary one in the trial test. -/
theorem test_flat {u : Joint} (ho : ok d n u) {F : Noise → Flattening} (hf : flatFamily F) :
    (∃ s t f m l, test d k j n u s t f m l) ↔
      ∃ s t w m l, test d k j n u s t (F w) m l := by
  constructor
  swap
  · rintro ⟨s, t, w, m, l, h⟩
    exact ⟨s, t, F w, m, l, h⟩
  rintro ⟨s, t, f, m, l, h⟩
  obtain ⟨hfirst, hsub, hstr, hpos, hbr, hgap, hav⟩ := h
  obtain ⟨w, hF, hL⟩ := hf.2.2.2 f hstr.1
  refine ⟨s, t, w, m, l, hfirst, hsub, ?_, ?_, ?_, hgap, hav⟩
  · obtain ⟨-, h0, hN⟩ := hstr
    refine ⟨hf.2.2.1 w, ?_⟩
    rw [hF]
    exact ⟨h0, hN⟩
  · unfold Flattening.height
    rw [hF]
    exact hpos
  obtain ⟨-, -, hiso, hfresh, -, -⟩ := hfirst
  obtain ⟨da, hda, -, -, hainj, -⟩ := hiso.1
  obtain ⟨db, hdb, -, -, hbinj, -⟩ := hfresh.1
  constructor
  · filter_upwards [hbr.1, Ioo_mem_nhdsGT (show s < s + da by linarith)] with x hx hx'
    have hne : (Passage.ray d.b.U (d.z 0) u.2.1 k d.θ).pos s ≠
        (Passage.ray d.b.U (d.z 0) u.2.1 k d.θ).pos x := fun he =>
      hx'.1.ne (hainj ⟨by linarith, by linarith⟩ ⟨by linarith [hx'.1], hx'.2.le⟩ he)
    unfold Flattening.angle at hx ⊢
    rw [hL _ _ hne]
    exact hx
  · filter_upwards [hbr.2, Ioo_mem_nhdsLT (show t - db < t by linarith)] with x hx hx'
    have hne : (Passage.ray d.b.U (d.z (u.1.2.2.2 n)) u.2.2 k d.θ).pos x ≠
        (Passage.ray d.b.U (d.z (u.1.2.2.2 n)) u.2.2 k d.θ).pos t := fun he =>
      hx'.2.ne (hbinj ⟨hx'.1.le, by linarith [hx'.2]⟩ ⟨by linarith, by linarith⟩ he)
    unfold Flattening.angle at hx ⊢
    rw [hL _ _ hne, hF]
    exact hx

-- 13h
theorem trialGraph (d : Exp Ω) (k : ℝ) (j n : ℕ)
    {F : Noise → Flattening} (hf : flatFamily F) :
    ∃ D : Joint → Prop, exhibits D ∧ ∀ u, ok d n u → centered d u →
      (D u ↔ d.realTrial k j u.1 n u.2.1 u.2.2) := by
  choose R hR using fun i => WallReadout.clockReader (around d.b.U (d.z i))
  choose A hA using fun i => WallReadout.angleReader (hR i)
  obtain ⟨code, hcode, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Par
  have hcm : Measurable code := by
    have h2 := continuous_snd.comp hcode
    have h3 := continuous_snd.comp h2
    have h4 := continuous_snd.comp h3
    exact (continuous_fst.comp hcode).measurable.prodMk
      ((continuous_fst.comp h2).measurable.prodMk
        ((Measurable.of_eval fun m =>
          ((continuous_apply m).comp (continuous_fst.comp h3)).measurable).prodMk
          ((continuous_fst.comp h4).measurable.prodMk (continuous_snd.comp h4).measurable)))
  let Φ : Joint × Par → Prop := fun x => ∃ i, trialF d k j n F (R 0) (R i) (A 0) (A i) i x
  have hΦ : Measurable Φ := Measurable.exists fun i =>
    measurable_trialF hf (hR 0).2.1 (hR i).2.1 (hR 0).1 (hR i).1 (hA 0).1 (hA i).1 i
  refine ⟨fun u => ∃ v : Noise, Φ (u, code v),
    ⟨{y | Φ (y.1, code y.2)}, ?_, fun u => Iff.rfl⟩, fun u ho hc => ?_⟩
  · exact measurableSet_setOfPred.2
      (hΦ.comp (measurable_fst.prodMk (hcm.comp measurable_snd)))
  have hΦu (p : Par) : Φ (u, p) ↔
      test d k j n u p.1 p.2.1 (F p.2.2.1) p.2.2.2.1 p.2.2.2.2 := by
    have key := trialF_iff (d := d) (k := k) (j := j) (n := n) ho hc hf (hR 0) (hA 0)
      (hR (u.1.2.2.2 n)) (hA (u.1.2.2.2 n)) p
    constructor
    · rintro ⟨i, hi⟩
      have hlab : u.1.2.2.2 n = i := hi.1
      subst hlab
      exact key.1 hi
    · exact fun h => ⟨_, key.2 h⟩
  rw [strictTest ho hc, test_flat ho hf]
  constructor
  · rintro ⟨v, h⟩
    have := (hΦu (code v)).1 h
    exact ⟨_, _, _, _, _, this⟩
  · rintro ⟨s, t, w, m, l, h⟩
    obtain ⟨v, hv⟩ := hsurj (s, t, w, m, l)
    refine ⟨v, (hΦu (code v)).2 ?_⟩
    rw [hv]
    exact h

end Versions
end Items

end IGBlueprint.Lib.N27_1.Q025
