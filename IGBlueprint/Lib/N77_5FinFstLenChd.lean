import IGBlueprint.Lib.N77_5FinFstLenCls
import IGBlueprint.Lib.N77_5FinFstLenLft

/-!
# Node 77.5, `LensStep`: the chord of a first path in one lens, on the clock of the lift

`ChT Z l b s t χ`: the chord `Z` of the lens `l` is the line `b` between the times `s` and `t`, seen in the chart, and `χ` is the time of `Z`.
`exists_cht` gives it for every ordered path; `cht_chord`, `cht_free`, `cht_half` and `cht_gap` read the properties of the chord.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinFst.Len

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N29_5Fin (lineArc Par)
open IGBlueprint.Lib.N77_5Second (Span gap pl)

local notation "I" => unitInterval

/-- The clock of a parametrized simple curve is continuous. -/
theorem par_cont {Z : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (P : Par Z r φ) : ContinuousOn φ I := by
  let g : I → I := fun u => ⟨φ u, P.mem u u.2⟩
  have hg : StrictMono g := fun u v huv => P.mono u.2 v.2 huv
  have hs : Function.Surjective g := fun u => by
    obtain ⟨t, ht, e⟩ := P.surj u u.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  have hc : Continuous g := hg.monotone.continuous_of_surjective hs
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)

/-- **The parts of a parametrized simple curve.** -/
theorem par_part {Z : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (P : Par Z r φ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    Z.part (φ x) (φ y) = Curve.ofFun fun u => r (x + (y - x) * u) := by
  have hJ : ∀ u ∈ Icc 0 (y - x), x + u ∈ I := fun u hu => ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩
  refine (N11_1FinFin.upTo_clock (F := fun u => r (x + u)) (G := fun u => Z.run (φ x + u)) (φ := fun u => φ (x + u) - φ x)
    (sub_nonneg.2 hxy) (by simp) (by simp) ?_ ?_ ?_ fun u hu => ?_).symm
  · intro u hu v hv huv
    exact sub_le_sub_right (P.mono.monotoneOn (hJ u hu) (hJ v hv) (by linarith)) _
  · exact ((par_cont P).comp (by fun_prop) hJ).sub continuousOn_const
  · exact ((N17_2Window.continuous_run Z).comp (by fun_prop)).continuousOn
  · simp only [add_sub_cancel]
    exact (P.run _ (hJ u hu)).symm

/-- The piece between the vertices is the arc of the line. -/
theorem btw_eq {b : Passage} (hb : b.line) {l : Lens} {s t : ℝ} (S : Span l b s t) : btw b l = arc b s t := by
  obtain ⟨φ, P⟩ := N29_5Fin.packed_par (pl hb)
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, b.packedLine.firstTime {pt (lineArc b.pos x)} = φ x :=
    fun x hx => by rw [← P.run x hx]; exact N29_5Fin.firstTime_run P.simple (P.mem x hx)
  unfold btw Curve.between
  rw [S.entry, S.exit, e1 s S.s0, e1 t S.t1]
  exact par_part P S.s0 S.t1 S.lt.le

/-- The chord `Z` of the lens `l` on the clock of the line `b`. -/
structure ChT (Z : Curve) (l : Lens) (b : Passage) (s t : ℝ) (χ : ℝ → ℝ) : Prop where
  simple : Z.Simple
  mem : ∀ τ ∈ Icc s t, χ τ ∈ I
  lo : χ s = 0
  hi : χ t = 1
  mono : StrictMonoOn χ (Icc s t)
  surj : ∀ u ∈ I, ∃ τ ∈ Icc s t, χ τ = u
  run : ∀ τ ∈ Icc s t, Z.run (χ τ) = inv l (pt (lineArc b.pos τ))
  part : ∀ σ ∈ Icc s t, ∀ τ ∈ Icc s t, σ ≤ τ → Z.part (χ σ) (χ τ) = (arc b σ τ).map (inv l)

variable {Y : Curve} {ι : Type} {L : ι → Lens}

theorem exists_cht (hL : Fam Y L) {X : Curve} {b : Passage} (h : Lift Y L X b) {i : ι} {s t : ℝ} (S : Span (L i) b s t) :
    ∃ χ, ChT (ch Y (L i) X) (L i) b s t χ := by
  have hv := (hL.inc i).1.1
  have hb := h.ord.triple.hb
  have hd : 0 < t - s := sub_pos.2 S.lt
  have hm : ∀ x ∈ I, s + (t - s) * x ∈ Icc s t := fun x hx => by constructor <;> nlinarith [hx.1, hx.2]
  have sub : Icc s t ⊆ I := Icc_subset_Icc S.s0.1 S.t1.2
  have hroom : ∀ τ ∈ Icc s t, pt (lineArc b.pos τ) ∈ closure (L i).room := fun τ hτ => N77_5Second.span_room hb S (h.ord.crosses i) hτ
  have hA : ContinuousOn (fun τ => pt (lineArc b.pos τ)) (Icc s t) := (N77_2Fin.arc_cont (pl hb)).mono sub
  have hAx : ContinuousOn (fun x => pt (lineArc b.pos (s + (t - s) * x))) I := hA.comp (by fun_prop) hm
  have hC : ContinuousOn (fun x => inv (L i) (pt (lineArc b.pos (s + (t - s) * x)))) I :=
    (inv_cont hv).comp hAx fun x hx => hroom _ (hm x hx)
  let p : RawCurve := ⟨fun u => inv (L i) (pt (lineArc b.pos (s + (t - s) * u))), hC.domRestrict⟩
  have hp : Function.Injective p := fun u v e => by
    have h1 := inv_inj hv (hroom _ (hm u u.2)) (hroom _ (hm v v.2)) e
    have h2 := N77_5Second.arc_inj hb (sub (hm u u.2)) (sub (hm v v.2)) h1
    exact Subtype.ext (mul_left_cancel₀ hd.ne' (add_left_cancel h2))
  have e : ch Y (L i) X = Curve.ofRaw p := by
    rw [ch_eq h, btw_eq hb S, arc, N62_7Fin.map_ofFun hAx hC]
    exact N17_2Chart.ofFun_eq fun u => rfl
  obtain ⟨φ, P⟩ := N29_5Fin.par_ofRaw hp
  rw [← e] at P
  have hq : ∀ τ ∈ Icc s t, (τ - s) / (t - s) ∈ I := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hd.le, (div_le_one hd).2 (by linarith [hτ.2])⟩
  have hq' : ∀ τ : ℝ, s + (t - s) * ((τ - s) / (t - s)) = τ := fun τ => by rw [mul_div_cancel₀ _ hd.ne']; ring
  have hrun : ∀ x ∈ I, p (projIcc 0 1 zero_le_one x) = inv (L i) (pt (lineArc b.pos (s + (t - s) * x))) := fun x hx => by
    rw [projIcc_of_mem _ hx]; rfl
  refine ⟨fun τ => φ ((τ - s) / (t - s)), P.simple, fun τ hτ => P.mem _ (hq τ hτ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_self, zero_div, P.zero]
  · simp only [div_self hd.ne', P.one]
  · intro σ hσ τ hτ hστ
    exact P.mono (hq σ hσ) (hq τ hτ) (div_lt_div_of_pos_right (by linarith) hd)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := P.surj u hu
    refine ⟨s + (t - s) * x, hm x hx, ?_⟩
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · intro τ hτ
    rw [P.run _ (hq τ hτ), hrun _ (hq τ hτ), hq']
  · intro σ hσ τ hτ hστ
    have hstep : (σ - s) / (t - s) ≤ (τ - s) / (t - s) := div_le_div_of_nonneg_right (by linarith) hd.le
    have hin : ∀ u ∈ I, σ + (τ - σ) * u ∈ Icc s t := fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2, hσ.1, hτ.2]
    have hAu : ContinuousOn (fun u => pt (lineArc b.pos (σ + (τ - σ) * u))) I := hA.comp (by fun_prop) hin
    rw [par_part P (hq σ hσ) (hq τ hτ) hstep, arc,
      N62_7Fin.map_ofFun hAu ((inv_cont hv).comp hAu fun u hu => hroom _ (hin u hu))]
    refine N1_2.ofFun_congr fun u hu => ?_
    have h1 : (σ - s) / (t - s) + ((τ - s) / (t - s) - (σ - s) / (t - s)) * u ∈ I := by
      have h3 := hq σ hσ
      have h4 := hq τ hτ
      constructor <;> nlinarith [hu.1, hu.2, h3.1, h4.2]
    have h2 : s + (t - s) * ((σ - s) / (t - s) + ((τ - s) / (t - s) - (σ - s) / (t - s)) * u) = σ + (τ - σ) * u := by
      field_simp
      ring
    show p (projIcc 0 1 zero_le_one _) = _
    rw [hrun _ h1, h2]

section Read

variable (hL : Fam Y L) {X : Curve} {b : Passage} (h : Lift Y L X b) {i : ι} {s t : ℝ} (S : Span (L i) b s t) {χ : ℝ → ℝ}
  (H : ChT (ch Y (L i) X) (L i) b s t χ)
include hL h S H

theorem cht_chord : Chord (ch Y (L i) X) := by
  have hv := (hL.inc i).1.1
  refine ⟨H.simple, ?_, ?_, ch_sub hL h i⟩
  · show (ch Y (L i) X).run 0 = _
    rw [← H.lo, H.run s ⟨le_rfl, S.lt.le⟩, ← S.entry]
    exact inv_left hv (N10_7.mem_closure_half_pt (by simp))
  · show (ch Y (L i) X).run 1 = _
    rw [← H.hi, H.run t ⟨S.lt.le, le_rfl⟩, ← S.exit]
    exact inv_left hv N17_2Chart.pole_mem

omit H in
/-- A time in the open gap gives an interior point of the chord. -/
theorem cht_half {τ : ℝ} (hτ : τ ∈ Icc s t) (h0 : τ ∈ Ioo (0 : ℝ) 1) (hg : b.pos (N29_5Fin.lt τ) ∈ gap (heldLift Y) ((heldLift Y).translate 1)) :
    inv (L i) (pt (lineArc b.pos τ)) ∈ half := by
  have T := h.ord.triple
  refine inv_room (hL.inc i).1.1 ?_
  have hcl := N77_5Second.span_room T.hb S (h.ord.crosses i) hτ
  rw [N77_5Second.arc_mid h0] at hcl ⊢
  refine mem_image_of_mem _ ?_
  have hcl' : b.pos (N29_5Fin.lt τ) ∈ closure (points (L i).dom) := N77_5Second.mem_closure_packed.1 hcl
  obtain ⟨z, -, e⟩ := (hL.inc i).1.2.1
  have ho := (N77_5Second.isOpen_gap T.ha T.hc).connectedComponentIn (x := b.pos (N29_5Fin.lt τ))
  obtain ⟨w, hw, hwm⟩ := mem_closure_iff.1 hcl' _ ho (mem_connectedComponentIn hg)
  rw [e] at hwm ⊢
  have e1 := connectedComponentIn_eq hwm
  have e2 := connectedComponentIn_eq hw
  exact e1 ▸ (e2 ▸ mem_connectedComponentIn hg :
    b.pos (N29_5Fin.lt τ) ∈ connectedComponentIn (gap (heldLift Y) ((heldLift Y).translate 1)) w)

omit H in
/-- The interior points of the chord are at times in the open gap. -/
theorem cht_gap {τ : ℝ} (hτ : τ ∈ Icc s t) (hh : inv (L i) (pt (lineArc b.pos τ)) ∈ half) :
    τ ∈ Ioo (0 : ℝ) 1 ∧ b.pos (N29_5Fin.lt τ) ∈ gap (heldLift Y) ((heldLift Y).translate 1) := by
  have T := h.ord.triple
  have hv := (hL.inc i).1.1
  have hcl := N77_5Second.span_room T.hb S (h.ord.crosses i) hτ
  obtain ⟨w, hw, e⟩ := hv.2.1 hh
  rw [(inv_spec hv hcl).2] at e
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨S.s0.1.trans hτ.1, hτ.2.trans S.t1.2⟩
  have hD : N29_5Fin.pk w = lineArc b.pos τ := OnePoint.coe_injective e
  have hD' := N29_5Fin.pk_mem w
  rw [hD] at hD'
  have h0 : τ ∈ Ioo (0 : ℝ) 1 := by
    rcases N29_5Fin.Icc_cases hτI with rfl | rfl | h0
    · rw [N29_5Fin.lineArc_zero] at hD'
      have h1 : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := hD'
      norm_num at h1
    · rw [N29_5Fin.lineArc_one] at hD'
      have h1 : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := hD'
      norm_num at h1
    · exact h0
  rw [N29_5Fin.lineArc_mid h0] at hD
  rw [← N29_5Fin.pk_injective hD]
  obtain ⟨z, -, e'⟩ := (hL.inc i).1.2.1
  rw [e'] at hw
  exact ⟨h0, connectedComponentIn_subset _ _ hw⟩

theorem cht_free : Free (ch Y (L i) X) := by
  intro u v hu huv hv
  obtain ⟨σ, hσ, rfl⟩ := H.surj u ⟨hu, huv.le.trans hv⟩
  obtain ⟨τ, hτ, rfl⟩ := H.surj v ⟨hu.trans huv.le, hv⟩
  have hστ := (H.mono.lt_iff_lt hσ hτ).1 huv
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := N77_5Second.inner_interval (S.s0.1.trans hσ.1) hστ (hτ.2.trans S.t1.2)
  obtain ⟨x, hx, hg⟩ := N77_5Second.exists_param h.ord.triple hp hpq hq
  have hx1 : σ < x := h1.trans_le hx.1
  have hx2 : x < τ := hx.2.trans_lt h2
  have hxI : x ∈ Icc s t := ⟨hσ.1.trans hx1.le, hx2.le.trans hτ.2⟩
  refine ⟨χ x, ⟨H.mono hσ hxI hx1, H.mono hxI hτ hx2⟩, ?_⟩
  rw [H.run x hxI]
  exact cht_half hL h S hxI ⟨hp.trans_le hx.1, hx.2.trans_lt hq⟩ hg

end Read

end IGBlueprint.Lib.N77_5FinFst.Len
