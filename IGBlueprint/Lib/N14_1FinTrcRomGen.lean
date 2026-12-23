import IGBlueprint.Lib.N14_1FinTrcRomRec
import IGBlueprint.Lib.N14_1FinTrcRomChr
import IGBlueprint.Lib.N14_1FinTrcRomCor
import IGBlueprint.Lib.N14_1FinTrcFwdLow

/-!
# Node 14.1, room at a tip: from a scene to the statement

`Sit`: the open set `W` for the tube is in the region of the test, clear of the box, of the records and of the curves `X`. `fit`: an inward chord which has made
a tame record fits into the scene. `room_of`: with the numbers of `core` the rest of the chord has room.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage eA)
open IGBlueprint.Lib.N7_3Fin (loc)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- **The data of a scene for a test.** -/
structure Sit (s : Side) (P Q : Tst) (V : Curve → Prop) (a : ℝ) (S : Region) (h₂ h₃ φ₁ : ℝ) (W : Set ℂ) : Prop where
  val : Q.E.valid
  tip : tipZone Q.E ⊆ Q.U ∩ S
  inW : ∀ z ∈ W, pt z ∈ Q.U ∧ pt z ∈ S ∧ pt z ∉ Q.E.F '' {z ∈ EndBox.frame | 0 ≤ z.re} ∧ pt z ∉ Q.R
  lev : ∀ p, p ∈ Q.R ∨ p ∈ Q.E.area → ¬ low h₂ p
  mrk : h₃ < 5 * a
  box : ∀ X, Cur s X → P.good X → V X → Disjoint X.trace Q.E.area
  crv : ∀ X, Cur s X → P.good X → V X → ∀ z ∈ W, pt z ∉ X.trace
  slb : ∀ X, Cur s X → P.good X → V X → ∀ h φ, |h - h₃| < 1 → 0 ≤ φ → φ < φ₁ → pt (hz s h φ) ∉ X.trace

/-- The zone at the tip contains the box of the pockets. -/
theorem tip_bx {E : EndBox} (hE : E.valid) : pt '' bxB (bF E) (3 / 8) ⊆ tipZone E := by
  set R : Set ℂ := Ioo (-(1 / 4)) (7 / 16) ×ℂ Ioo (-1) 1
  have hR : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRf : R ⊆ fr := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h1 : IsOpen (pt '' (bF E '' R)) := OnePoint.isOpenMap_coe _
    (N14_1FinTrcInn.open_image hR ((bF_cont hE).mono hRf) ((bF_inj hE).mono hRf))
  refine Subset.trans (image_mono (image_mono fun z hz => ?_)) (interior_maximal ?_ h1)
  · exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have := fr_frame (hRf hz)
    exact ⟨z, ⟨this, by linarith [hz.1.1], hz.1.2.le, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩, (bF_pt hE this).symm⟩

variable {s : Side} {P Q : Tst} {V : Curve → Prop} {a b h₂ h₃ φ₁ φ₃ s₀ s₁ : ℝ} {S : Region} {W O N : Set ℂ} {A : Set Sph}

/-- **A chord with a tame record fits.** -/
theorem fit (T : Sit s P Q V a S h₂ h₃ φ₁ W) (hOW : O ⊆ W) (hs : s₀ ≤ 1)
    (hNW : N ⊆ bF Q.E '' {z | -s₀ < z.re ∧ z.re < 0 ∧ |z.im| < 3 / 4} ∪ W)
    {X : Curve} {d : ChordData} (hX : Cur s X) (hP : P.good X) (hV : V X) (hd : InS s X d) {c : Stage} {t : ℝ≥0}
    (hu : N11_3Fin.Usable d.w c) (hsl : SlitMap c t) (hy : RecV Q ((c.segment t).map d.f)) :
    ∃ y₀ S₀ K₁, Fit (bF Q.E) s (1 / 4) (3 / 8) h₂ h₃ φ₁ O N (d.f ∘ c.zipChart t) s.opp X.trace (d.f '' (c.segment t).trace) y₀ S₀ K₁ := by
  have hD := inS_dom hX hd
  have hE := T.val
  have ht := hsl.2.2.1
  set y := (c.segment t).map d.f
  have htr : (c.segment t).trace ⊆ closure half := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := (N10_7Fin.mem_seg hu.good.1).1 hp
    exact closed_pt ((N6_4Fin.cut_of hu.good ht).up _ ⟨r, ⟨zero_le, hr⟩, rfl⟩)
  have hfc : ContinuousOn d.f (c.segment t).trace := hD.cht.cont.mono htr
  have eS : d.f '' (c.segment t).trace = y.trace := (N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hfc).symm
  have hrc := N1_2.continuousOn_run (c.segment t)
  have hcf : ContinuousOn (d.f ∘ (c.segment t).run) unitInterval := hfc.comp hrc fun r hr => ⟨r, hr, rfl⟩
  have ey : y = Curve.ofFun (d.f ∘ (c.segment t).run) := rfl
  have hsm : y.Simple := by
    rw [ey]
    exact N11_3Fin.simple_ofFun hcf fun r hr r' hr' e => hsl.2.2.2 hr hr' (hD.cht.inj (htr ⟨r, hr, rfl⟩) (htr ⟨r', hr', rfl⟩) e)
  have hfin : y.finish = d.f (pt (c.η t)) := by
    rw [ey, (N11_3Fin.ends_ofFun hcf).2]
    obtain ⟨U, -, ⟨-, h0, -⟩⟩ := StrongMarkov.zipChart_chord hu.good.2.2.1 hu.good.2.2.2 hu.good.1 hu.good.2.1 ht
    have h1 := (zp_stage (a := c) ⟨hu.good.1, hu.good.2.2.1.1, hu.good.2.2.2⟩ ht (by rw [hu.good.2.1]; exact ENNReal.coe_lt_top)).2.1
    exact congrArg d.f (h0.symm.trans h1)
  obtain ⟨y₀, hy₀, S₀, K₁, e1, e2, e3, e4, e5, e6, e7⟩ := rec_split hE hsm hy
  have hfr0 : (⟨0, y₀⟩ : ℂ) ∈ fr := ⟨⟨by norm_num, by norm_num⟩, by show -4 < y₀; linarith [hy₀.1], by show y₀ < 4; linarith [hy₀.2]⟩
  have hXb := T.box X hX hP hV
  have har : ∀ z ∈ fr, pt (bF Q.E z) ∈ Q.E.area := fun z hz => ⟨z, fr_frame hz, (bF_pt hE (fr_frame hz)).symm⟩
  have hτ : d.f (pt (c.η t)) = pt (bF Q.E ⟨0, y₀⟩) := hfin.symm.trans e1
  have hSl := slt_of hD hu.good ht hu.inj (by rw [hτ]; exact hE.2.2 (har _ hfr0)) (by rw [hτ]; exact fun h => disjoint_left.1 hXb h (har _ hfr0))
  rw [hτ, eS] at hSl
  rw [eS]
  have hS0 : S₀ ⊆ bF Q.E '' fr := e6.trans (image_mono fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  have hXc : IsClosed X.trace := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hW : ∀ z ∈ W, pt z ∉ y.trace ∧ pt z ∉ X.trace := fun z hz => by
    obtain ⟨-, -, a3, a4⟩ := T.inW z hz
    refine ⟨fun h => ?_, T.crv X hX hP hV z hz⟩
    rcases rec_off hy h with h1 | ⟨w, hw, e⟩
    · exact a4 h1
    · exact a3 ⟨w, ⟨hw.1, hw.2.2.1⟩, e⟩
  refine ⟨y₀, S₀, K₁, hSl, hy₀, ?_, fun p hp => T.lev p ?_, T.slb X hX hP hV, e2, e3, ?_, ?_, e6, fun z hz h1 h2 => ?_,
    fun z hz => hW z (hOW hz), fun z hz => ?_⟩
  · rw [← e1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · exact (rec_off hy hp).imp_right fun ⟨w, hw, e⟩ => ⟨w, hw.1, e⟩
  · exact N1_1.isOpen_H.isClosed_compl.union (e4.union (hXc.preimage OnePoint.continuous_coe))
  · rw [inter_union_distrib_left]
    have : S₀ ∩ pt ⁻¹' X.trace = ∅ := by
      refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨w, hw, rfl⟩ := hS0 hz
      exact disjoint_left.1 hXb hz' (har w hw)
    rw [this, union_empty]; exact e5
  · rintro (h3 | h3)
    · exact e7 z hz h1 h2 h3
    · exact disjoint_left.1 hXb h3 (har z hz)
  · rcases hNW hz with ⟨w, hw, rfl⟩ | h1
    · have a1 := abs_lt.1 hw.2.2
      have hwf : w ∈ fr := ⟨⟨by linarith [hw.1], by linarith [hw.2.1]⟩, by linarith [a1.1], by linarith [a1.2]⟩
      refine ⟨?_, fun h => disjoint_left.1 hXb h (har w hwf)⟩
      rw [bF_pt hE (fr_frame hwf)]
      exact rec_front hE hy hwf hw.2.1 (by linarith [hw.2.2])
    · exact hW z h1

theorem cum_zero_of {w : Word} {i : Side} {x : ℝ} (h : ∀ p ∈ w.atSide i, x < |p.1|) : w.cum i x = 0 := by
  rw [N14_1.cum_list']
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact ite_eq_right (not_le.2 (h p hp))

theorem cum_total_of {w : Word} {i : Side} {x : ℝ} (h : ∀ p ∈ w.atSide i, |p.1| ≤ x) : w.cum i x = w.total i := by
  unfold Word.cum Word.total
  exact Finset.sum_congr rfl fun j _ => ite_eq_left (h _ (List.get_mem _ _))

theorem total_after {d : ChordData} (ho : d.w.ordered) {c : Stage} (hc : c ∈ StrongMarkov.GoodSt) {t : ℝ≥0} (i : Side) :
    (d.after c t).w.total i = d.w.total i := by
  have h1 : ∀ w : Word, w.total i = ((w.atSide i).map Prod.snd).sum := fun w => by
    unfold Word.total; exact Fin.sum_univ_fun_getElem (w.atSide i) Prod.snd
  rw [h1, h1, after_side ho hc, List.map_map]; rfl

/-- **Room from a scene.** -/
theorem room_of (T : Sit s P Q V a S h₂ h₃ φ₁ W) (K : Scn (bF Q.E) s (1 / 4) (3 / 8) h₂ h₃ φ₁ φ₃ s₀ s₁ O N A) (hs : s₀ ≤ 1) (hOW : O ⊆ W)
    (hNW : N ⊆ bF Q.E '' {z | -s₀ < z.re ∧ z.re < 0 ∧ |z.im| < 3 / 4} ∪ W) (hA : ∀ z ∈ O, pt z ∉ A → low (-b) (pt z)) {δ ρ M : ℝ}
    (h1 : 0 < δ) (h2 : 0 < ρ) (h3 : 0 < M) (hG : ∀ Φ j X S' y₀ S₀ K₁, Fit (bF Q.E) s (1 / 4) (3 / 8) h₂ h₃ φ₁ O N Φ j X S' y₀ S₀ K₁ →
      Got (bF Q.E) s (3 / 8) h₃ φ₃ O A δ ρ M Φ j X) : RomVS s P Q V a b S := by
  have hE := T.val
  set P' : ℕ → Region := fun i => if i = 0 then tipZone Q.E else if i = 1 then pt '' O else Aᶜ
  have hz2 : ∀ p ∈ tipZone Q.E, p ∈ Q.U ∧ p ∈ S ∧ p ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re} := fun p hp => by
    refine ⟨(T.tip hp).1, (T.tip hp).2, ?_⟩
    rintro ⟨w, hw, e⟩
    obtain ⟨w', hw', e'⟩ := interior_subset hp
    have := hE.2.1 hw.1 hw'.1 (e.trans e'.symm)
    rw [this] at hw; linarith [hw.2, hw'.2.2.1]
  have hz1 : ∀ p ∈ pt '' O, p ∈ Q.U ∧ p ∈ S ∧ p ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a1, a2, a3, -⟩ := T.inW z (hOW hz)
    exact ⟨a1, a2, fun ⟨w, hw, e⟩ => a3 ⟨w, ⟨hw.1, by linarith [hw.2]⟩, e⟩⟩
  refine ⟨⟨3, P'⟩, min δ (min ρ (1 / M)), by positivity, ⟨by norm_num, ?_⟩, rfl, ?_, ?_⟩
  · intro i _
    show IsOpen (if i = 0 then _ else if i = 1 then _ else _)
    split_ifs
    · exact isOpen_interior
    · exact OnePoint.isOpenMap_coe _ K.oO
    · exact K.cA.isOpen_compl
  · rintro c ⟨r, ⟨r0, r3, rm⟩, hr⟩
    have m0 : r 0 ≤ r 1 := rm 0 (by norm_num)
    have m1 : r 1 ≤ r 2 := rm 1 (by norm_num)
    have m2 : r 2 ≤ r 3 := rm 2 (by norm_num)
    have r3 : r 3 = 1 := r3
    have q0 := hr 0 (by norm_num)
    have q1 := hr 1 (by norm_num)
    have q2 := hr 2 (by norm_num)
    rw [N15_1.trace_part c (by linarith) m0 (by linarith)] at q0
    rw [N15_1.trace_part c (by linarith) m1 (by linarith)] at q1
    rw [N15_1.trace_part c (by linarith) m2 (by linarith)] at q2
    have q0 : c.run '' Icc (r 0) (r 1) ⊆ tipZone Q.E := q0
    have q1 : c.run '' Icc (r 1) (r 2) ⊆ pt '' O := q1
    have q2 : c.run '' Icc (r 2) (r 3) ⊆ Aᶜ := q2
    refine ⟨r 2, ⟨by linarith, by linarith⟩, ?_, fun u hu => ?_⟩
    · obtain ⟨z, hz, e⟩ := q1 ⟨r 2, ⟨m1, le_rfl⟩, rfl⟩
      rw [← e]
      exact hA z hz (e ▸ q2 ⟨r 2, ⟨le_rfl, m2⟩, rfl⟩)
    · rcases le_total u (r 1) with h | h
      · exact hz2 _ (q0 ⟨u, ⟨by rw [r0]; exact hu.1, h⟩, rfl⟩)
      · exact hz1 _ (q1 ⟨u, ⟨h, hu.2⟩, rfl⟩)
  · intro X d y hX hP hV hd hgd hF hy c t hu hsl e
    subst e
    have hD := inS_dom hX hd
    have ht := hsl.2.2.1
    have hc := hu.good
    obtain ⟨y₀, S₀, K₁, hf⟩ := fit T hOW hs hNW hX hP hV hd hu hsl hy
    obtain ⟨g, hg, g1, g2, ⟨x, hx, g3, g4⟩, -⟩ := hG _ _ _ _ _ _ _ hf
    have ho : d.w.ordered := hd.legal.1
    refine ⟨g, hg, fun i u hu0 => ?_, ?_⟩
    · have hmin1 : min δ (min ρ (1 / M)) ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
      have hmin2 : min δ (min ρ (1 / M)) ≤ 1 / M := (min_le_right _ _).trans (min_le_right _ _)
      by_cases hi : i = s
      · subst hi
        have he : (d.after c t).w.atSide i = [] := by rw [after_side ho hc, hd.only]; rfl
        have h0 : ∀ v, (d.after c t).w.cum i v = 0 := fun v => cum_zero_of (by rw [he]; simp)
        refine ⟨fun _ => h0 _, fun _ => ?_⟩
        rw [h0]; unfold one; rw [ite_eq_right (by cases i <;> simp [Side.opp])]
      · obtain rfl : i = s.opp := by cases i <;> cases s <;> simp_all [Side.opp]
        have hm : ∀ p ∈ (d.after c t).w.atSide s.opp, ρ * g ≤ |p.1| ∧ |p.1| ≤ M * g := by
          intro p hp
          rw [after_side ho hc] at hp
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
          have hsg := mark_sign ho hm
          refine ⟨g2 _ fun w hw e => ?_, le_trans (mark_le hD hc ht hsg (b := 5 * a) (hF _ m hm) hx (fun h => ?_) ?_) g4⟩
          · refine mark_off hD hc ht hsg ?_
            rw [show d.f (c.zipChart t _) = _ from e]
            obtain ⟨v, hv, rfl⟩ := hw
            exact H_iff.1 (K.up (bxR_fr (by norm_num) hv))
          · rw [show d.f (c.zipChart t _) = _ from g3] at h
            exact hf.high _ h ((hz_low _).2 (by linarith [K.wide.1]))
          · rw [show d.f (c.zipChart t _) = _ from g3]
            exact (hz_low _).2 T.mrk
        refine ⟨fun h => cum_zero_of fun p hp => ?_, fun h => ?_⟩
        · exact lt_of_lt_of_le (h.trans_le (mul_le_mul_of_nonneg_right hmin1 hg.le)) (hm p hp).1
        · have h5 : M * g < u := by
            have h6 := h.trans_le (mul_le_mul_of_nonneg_right hmin2 hu0)
            rw [one_div, inv_mul_eq_div, lt_div_iff₀ h3] at h6
            linarith
          rw [cum_total_of fun p hp => (hm p hp).2.trans h5.le, total_after ho hc]
          unfold one; rw [ite_eq_left rfl]
    · obtain ⟨e, r, e1, e2, e3⟩ := g1 P' (tip_bx hE) subset_rfl subset_rfl
      refine ⟨e, r, e1, e2, fun i hi z hz p hp => e3 i hi z hz ⟨?_, hp.2⟩⟩
      exact lt_of_lt_of_le (show sdist z p < _ from hp.1) (min_le_left _ _)

end IGBlueprint.Lib.N14_1FinTrcRom
