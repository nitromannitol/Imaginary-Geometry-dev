import IGBlueprint.Lib.N47_2FinLawEsc
import IGBlueprint.Lib.N47_2FinLawKer
import IGBlueprint.Lib.N47_2FinPieDsc
import IGBlueprint.Lib.N43_4FinFrm

/-!
# Node 47.2, step `LawStep`: the chart of a cell in the disc, and its pins

`Stp`: the slit of a stopped word, its two walks, and the normalized lift of its chart. `cellAt`: the chart of a cell in the disc: the code
of the cell, dilated, followed by the chart of the slit. `cell_pins`: **the lift of its secants is the one along the banks.**
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie

structure Stp (d : Candidate) (u : ℂ) (f : SphereMap) (q : Curve) (Z : BankPair) (Y : Curve) (l : ℂ → ℝ) : Prop where
  u : u ∈ H
  e : d.e ∈ frontier half
  e0 : d.e ≠ pt 0
  geo : N42_1Fin.Geo f q
  hol : DifferentiableOn ℂ (localCoord f) H
  tip : q.finish ∈ half
  off : ∀ s : Side, ∀ x : ℝ, x ≠ 0 → realPt x ∈ (Z s).trace → f (realPt x) ∉ q.trace
  ord : frontierOrder (Z .left) (Z .right) Y
  y0 : Y.start = pole
  y1 : Y.finish = pt 0
  far : Far (localCoord f) l

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps}

theorem Far.add {G : ℂ → ℂ} (h : Far G l) (a : ℝ) : Far (fun z => G z + a) l := by
  obtain ⟨C, hC⟩ := h.near
  refine ⟨h.hol.add_const _, fun z hz w hw e => h.inj hz hw (add_right_cancel e), fun z hz => ?_, ⟨h.lift.1, fun z hz => ?_⟩,
    ⟨C + |a|, fun z hz => ?_⟩, h.top⟩
  · show 0 < (G z + a).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h.up hz
  · rw [deriv_add_const]; exact h.lift.2 z hz
  · have e : G z + a - z = (G z - z) + a := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hC z hz) (by simp))

/-- The chart of the slit in the outward half-plane. -/
def Gx (d : Candidate) (f : SphereMap) (z : ℂ) : ℂ := localCoord f z + root d

/-- The chart of a cell in the disc. -/
def cellAt (d : Candidate) (u : ℂ) (f : SphereMap) (L : ℂ → ℂ → ℝ) (c : Cod) (ρ : ℝ) (b : Steps) : RoundCell :=
  ⟨(d.place u ∘ f) ∘ c.sp ∘ dilation ρ, fun z w => L (c.f (ρ * z)) (c.f (ρ * w)) + c.tn (ρ * z) (ρ * w), b⟩

namespace Stp

variable (h : Stp d u f q Z Y l)
include h

theorem pt_loc {z : ℂ} (hz : z ∈ closure H) : f (pt z) = pt (localCoord f z) := by
  refine (pt_value fun e => ?_).symm
  rcases N7_3Fin.closed_cases (pt_cl hz) with h1 | h1 | ⟨x, h1⟩
  · exact N17_2Comp.pole_not_mem_half (e ▸ (h.geo.up h1).1)
  · exact OnePoint.coe_ne_infty z h1
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [h1, N7_3Fin.realPt_zero, h.geo.tip] at e
      exact N17_2Comp.pole_not_mem_half (e ▸ h.tip)
    · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hx
      rw [h1] at e
      rcases h.geo.bd s x hs with h2 | ⟨y, -, h2⟩
      · exact h.geo.fin (e ▸ h2)
      · rw [e] at h2; exact N42_1Fin.realPt_ne_pole _ h2.symm

theorem loc_cont : ContinuousOn (localCoord f) (closure H) :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2
    ((h.geo.cont.comp OnePoint.continuous_coe.continuousOn fun _ hz => pt_cl hz).congr fun _ hz => (h.pt_loc hz).symm)

theorem farx : Far (Gx d f) l := h.far.add _

theorem gx_cont : ContinuousOn (Gx d f) (closure H) := h.loc_cont.add continuousOn_const

/-- The chart of the slit in the outward half-plane, on the sphere. -/
theorem out_eq {x : Sph} (hx : x ∈ closure half) : toOut u (d.place u (f x)) = translate ((root d : ℝ) : ℂ) (f x) := by
  rw [place_eq u h.e h.e0]
  show exchange (diskToHalf u (roundIn u (exchange (translate _ (f x))))) = _
  rw [(dth_roundIn h.u (N17_2Raw.mapsTo_exchange (tr_cl _ (h.geo.maps hx)))).2, N3_2.exchange_exchange]

theorem out_pt {z : ℂ} (hz : z ∈ closure H) : toOut u (d.place u (f (pt z))) = pt (Gx d f z) := by
  rw [h.out_eq (pt_cl hz), h.pt_loc hz]; rfl

theorem half_walk (s : Side) : (Z s).Simple ∧ halfChord (Z s) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.ord
  cases s; exacts [⟨h1, h3⟩, ⟨h2, h4⟩]

theorem walk_seen (s : Side) : (Z s).trace ⊆ N42_1Fin.Seen f q :=
  N42_1Fin.Geo.seen_of (h.half_walk s).2.2.2 fun _ x hx => h.off s x (N42_1Fin.ray_ne hx)

/-- The chart of the slit is injective on what is seen. -/
theorem gx_inj {z w : ℂ} (hz : z ∈ closure H) (hw : w ∈ closure H) (hz' : pt z ∈ N42_1Fin.Seen f q) (hw' : pt w ∈ N42_1Fin.Seen f q)
    (e : Gx d f z = Gx d f w) : z = w := by
  have h1 : localCoord f z = localCoord f w := add_right_cancel e
  exact OnePoint.coe_injective (h.geo.inj_seen hz' hw' ((h.pt_loc hz).trans ((congrArg pt h1).trans (h.pt_loc hw).symm)))

variable (hc : Rel K p (Z .left) (Z .right) n c)
include hc

theorem code_seen {z : ℂ} (hz : z ∈ closure H) : pt (c.f z) ∈ N42_1Fin.Seen f q := by
  rcases (cl_iff.1 hz).lt_or_eq with h1 | h1
  · exact Or.inl ⟨_, hc.up z h1, rfl⟩
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1.symm)
    rw [e]
    rcases le_total 0 z.re with h2 | h2
    · exact h.walk_seen .right (hc.rgt _ h2)
    · exact h.walk_seen .left (hc.lft _ h2)

omit h in
theorem code_cl {z : ℂ} (hz : z ∈ closure H) : c.f z ∈ closure H := cl_iff.2 (hc.geom.gim hz)

theorem code_dif {z w : ℂ} (hz : z ∈ closure H) (hw : w ∈ closure H) (hzw : z ≠ w) : (c.f z, c.f w) ∈ Dif (Gx d f) := by
  have h1 : c.f z ≠ c.f w := fun e => hzw (hc.geom.ginj hz hw e)
  exact ⟨⟨code_cl hc hz, code_cl hc hw⟩, h1, fun e => h1 (h.gx_inj (code_cl hc hz) (code_cl hc hw) (h.code_seen hc hz) (h.code_seen hc hw) e)⟩

/-- The chart of the cell in the outward half-plane. -/
theorem cell_chart (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ closure H) : (cellAt d u f L c ρ b).chart u (pt z) = pt (Gx d f (c.f (ρ * z))) := by
  show toOut u (d.place u (f (c.sp (pt (ρ * z))))) = _
  rw [hc.val _ (dil_mem hρ hz), h.out_pt (code_cl hc (dil_mem hρ hz))]

theorem cell_loc (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ closure H) : localCoord ((cellAt d u f L c ρ b).chart u) z = Gx d f (c.f (ρ * z)) := by
  show value ((cellAt d u f L c ρ b).chart u (pt z)) = _
  rw [h.cell_chart hc hρ hz]; rfl

/-- **The lift of the secants.** -/
theorem cell_pair (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) :
    PairLift (closure H) (localCoord ((cellAt d u f L c ρ b).chart u)) (cellAt d u f L c ρ b).turn := by
  refine pair_dil (f := fun z => Gx d f (c.f z)) (L := fun z w => L (c.f z) (c.f w) + c.tn z w) hρ ⟨?_, fun z hz w hw hzw => ?_⟩
    fun z hz => h.cell_loc hc hρ hz
  · refine ContinuousOn.add (hL.cont.comp (f := fun q : ℂ × ℂ => (c.f q.1, c.f q.2)) ?_ fun q hq => h.code_dif hc hq.1 hq.2.1 hq.2.2) c.tn_cont
    have hfc := hc.geom.gcont
    exact (hfc.comp continuousOn_fst fun q hq => hq.1).prodMk (hfc.comp continuousOn_snd fun q hq => hq.2.1)
  · have hd := h.code_dif hc hz hw hzw
    obtain ⟨h1, h2⟩ := hL.arg _ _ hd
    obtain ⟨h3, h4⟩ := hc.pair z hz w hw hzw
    refine ⟨?_, by show L _ _ + _ = L _ _ + _; rw [h2, h4]⟩
    have h5 := argMul h1 h3
    have h6 : c.f w - c.f z ≠ 0 := sub_ne_zero.2 hd.2.1.symm
    rwa [div_mul_div_cancel₀ h6] at h5

end Stp

/-! ### The diagonal -/

theorem seq_punct (z : ℂ) : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
  · have h7 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h7.const_add z
  · intro e
    have h7 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) = 0 := by simpa using e
    have h9 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h7
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact this.ne' h9

variable {L₁ R₁ : Curve}

/-- **The lift of the derivative of a code.** -/
theorem Rel.diag (hc : Rel K p L₁ R₁ n c) :
    Lift H c.f c.ar ∧ ∀ z ∈ H, Tendsto (fun w => c.tn z w) (𝓝[≠] z) (𝓝 (c.ar z)) := by
  have hi : InjOn c.f H := hc.geom.ginj.mono subset_closure
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have h2I : 2 * Complex.I ∈ H := by show (0 : ℝ) < (2 * Complex.I).im; simp
  have hne : Complex.I ≠ 2 * Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
  obtain ⟨m, hm, he⟩ := N29_5Fin.exists_log_convex convex_H isOpen_H ⟨_, hI⟩ (hc.hol.deriv isOpen_H).continuousOn
    fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hc.hol hi hz
  have hl : Lift H c.f fun z => (m z).im := ⟨Complex.continuous_im.comp_continuousOn hm, fun z hz => N27_1Fin.argOf_im (he z hz)⟩
  obtain ⟨S, hS⟩ := exists_sec hc.hol hi hl
  have hP := N27_3Fin.pairLift_mono hc.pairLift subset_closure
  obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff (hP.2 _ hI _ h2I hne).1 (hS.pair.2 _ hI _ h2I hne).1
  have hts : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → c.tn z w = S (z, w) + j * fullTurn := fun z hz w hw hzw => by
    have := (pair_const_H hP hS.pair hz hw hzw hI h2I hne).trans hj
    linarith
  have hlim : ∀ z ∈ H, Tendsto (fun w => c.tn z w) (𝓝[≠] z) (𝓝 ((m z).im + j * fullTurn)) := fun z hz => by
    have h1 : ContinuousAt (fun w => S (z, w)) z := ContinuousAt.comp (g := S) (f := fun w : ℂ => (z, w))
      ((hS.cont (z, z) ⟨hz, hz⟩).continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)) (by fun_prop)
    have h2 := h1.tendsto
    rw [hS.diag z hz] at h2
    refine ((h2.mono_left nhdsWithin_le_nhds).add_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz)] with w h3 h4
    exact (hts z hz w h4 fun e => h3 e.symm).symm
  have har : ∀ z ∈ H, c.ar z = (m z).im + j * fullTurn := fun z hz =>
    tendsto_nhds_unique (hc.arg z hz) ((hlim z hz).comp (seq_punct z))
  refine ⟨⟨(hl.1.add continuousOn_const).congr har, fun z hz => ?_⟩, fun z hz => by rw [har z hz]; exact hlim z hz⟩
  rw [har z hz]; exact (N29_1.argOf_add_int_mul j).2 (hl.2 z hz)

namespace Stp

variable (h : Stp d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
include h hc

omit h in
theorem cell_arg (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) :
    (cellAt d u f L c ρ b).arg z = l (c.f (ρ * z)) + c.ar (ρ * z) := by
  have hz' := dil_memH hρ hz
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h1 : Tendsto (fun w : ℂ => (ρ : ℂ) * w) (𝓝[≠] z) (𝓝[≠] ((ρ : ℂ) * z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw e using hw (mul_left_cancel₀ hρ' e)
  have h2 : Tendsto c.f (𝓝[≠] ((ρ : ℂ) * z)) (𝓝[≠] (c.f (ρ * z))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hc.hol.differentiableAt (isOpen_H.mem_nhds hz')).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz')] with w hw hwH e
    exact hw (hc.geom.ginj (subset_closure hwH) (subset_closure hz') e)
  exact (((hL.diag _ (hc.up _ hz')).comp (h2.comp h1)).add ((hc.diag.2 _ hz').comp h1)).limUnder_eq

theorem cell_lift (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) :
    Lift H (localCoord ((cellAt d u f L c ρ b).chart u)) (cellAt d u f L c ρ b).arg := by
  have h1 : Lift H (fun z : ℂ => (ρ : ℂ) * z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
    have e : deriv (fun z : ℂ => (ρ : ℂ) * z) z = ρ := by simp
    rw [e]
    exact ⟨Complex.ofReal_ne_zero.2 hρ.ne', by simp [cis, abs_of_pos hρ]⟩⟩
  have hd : DifferentiableOn ℂ (fun z : ℂ => (ρ : ℂ) * z) H := (differentiable_id.const_mul _).differentiableOn
  have hm : MapsTo (fun z : ℂ => (ρ : ℂ) * z) H H := fun z hz => dil_memH hρ hz
  have h2 := N14_1.lift_comp_on isOpen_H isOpen_H hc.hol hd hm hc.diag.1 h1
  have h3 := N14_1.lift_comp_on isOpen_H isOpen_H h.farx.hol (hc.hol.comp hd hm) (fun z hz => hc.up _ (hm hz)) h.farx.lift h2
  have h4 := N43_4Fin.lift_congr h3 (g := localCoord ((cellAt d u f L c ρ b).chart u)) fun z hz => h.cell_loc hc hρ (subset_closure hz)
  have e : EqOn (cellAt d u f L c ρ b).arg (fun z => l ((c.f ∘ fun z : ℂ => (ρ : ℂ) * z) z) + (c.ar (ρ * z) + 0)) H := fun z hz => by
    rw [cell_arg hc hL hρ hz]; show _ = l _ + (c.ar (ρ * z) + 0); rw [add_zero]; rfl
  exact ⟨h4.1.congr e, fun z hz => by rw [e hz]; exact h4.2 z hz⟩

/-- **The pins of a cell.** -/
theorem cell_pins (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) : (cellAt d u f L c ρ b).pins u (Z.projected (d.place u ∘ f)) := by
  refine ⟨h.cell_pair hc hL hρ, h.cell_lift hc hL hρ, ?_⟩
  obtain ⟨s, h0, htt, ht1, hx, hy, hi, ex, ey, hth, hlim, hpin⟩ := hc.pin
  have hZs : s.select (Z .left) (Z .right) = Z s := by cases s <;> rfl
  rw [hZs] at hi ex ey hth
  obtain ⟨hs, hh⟩ := h.half_walk s
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  set W := vl (Z s) with hW
  have ht : c.t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  have ht' : c.t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
  -- the bank in the outward half-plane
  set Φ : SphereMap := translate ((root d : ℝ) : ℂ) ∘ f with hΦ
  have hsub : (Z s).trace ⊆ closure half := hh.2.2
  have hPc := (placeStep d u h.u h.e h.e0).1
  have hPb := (placeStep d u h.u h.e h.e0).2.2.1
  have hPcl : closure disc = d.place u '' closure half := (N38_1Fin.frontier_strip (strip_place h.u h.e h.e0)).2.1
  have hoc : ContinuousOn (toOut u) (closure disc) :=
    (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u h.u)).continuousOn
  have e1 : ((Z.projected (d.place u ∘ f)) s).map (toOut u) = (Z s).map Φ := by
    show ((Z s).map (d.place u ∘ f)).map (toOut u) = _
    rw [N17_2Chart.map_map compact_chalf compact_cdisc hsub (hPc.comp h.geo.cont h.geo.maps) (fun x hx => by
      rw [hPcl]; exact mem_image_of_mem _ (h.geo.maps hx)) hoc]
    exact N17_2Chart.map_congr hsub fun x hx => h.out_eq hx
  have hΦc : ContinuousOn Φ (Z s).trace := (N5_2.continuous_translate _).comp_continuousOn (h.geo.cont.mono hsub)
  have hΦi : InjOn Φ (Z s).trace := fun x hx y hy e => h.geo.inj_seen (h.walk_seen s hx) (h.walk_seen s hy) (tr_inj _ e)
  obtain ⟨σ, hσ⟩ := exists_seen hΦc hΦi
  have hrun : ∀ r ∈ Ico (0 : ℝ) 1, Φ ((Z s).run r) = pt (Gx d f (W r)) := fun r hr => by
    have h1 := pt_vl hs hh hr
    rw [← h1]
    show translate _ (f (pt (W r))) = _
    rw [h.pt_loc (cl_iff.2 (p1.up r hr))]; rfl
  have hinjW : ∀ r t, 0 ≤ r → r < t → t < 1 → Gx d f (W r) ≠ Gx d f (W t) := fun r t h1 h2 h3 e => by
    have hr : r ∈ Ico (0 : ℝ) 1 := ⟨h1, h2.trans h3⟩
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h1.trans h2.le, h3⟩
    have h4 : Φ ((Z s).run r) = Φ ((Z s).run t) := by rw [hrun r hr, hrun t ht, e]
    exact h2.ne (hs (Ico_subset_Icc_self hr) (Ico_subset_Icc_self ht)
      (hΦi (run_mem _ (Ico_subset_Icc_self hr)) (run_mem _ (Ico_subset_Icc_self ht)) h4))
  obtain ⟨A, hA1, hA2, hA3⟩ := escape hL p1 p3 hinjW
  obtain ⟨a, ha1, ha2⟩ := escape_curve hσ (v := Gx d f ∘ W) (fun r hr => by rw [hrun r hr]; rfl) hA1 hA2
  have hσI : ∀ r ∈ Ico (0 : ℝ) 1, σ r ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨(hσ.mem (Ico_subset_Icc_self hr)).1, by rw [← hσ.one]; exact hσ.mono (Ico_subset_Icc_self hr) ⟨zero_le_one, le_rfl⟩ hr.2⟩
  have hdiv : ∀ {x : ℝ}, x ∈ s.ray → x / ρ ∈ s.ray := fun {x} hx => by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * (x / ρ)
    rw [← mul_div_assoc]; exact div_pos h1 hρ
  have hcast : ∀ x : ℝ, (ρ : ℂ) * ((x / ρ : ℝ) : ℂ) = x := fun x => by
    have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    rw [Complex.ofReal_div]; field_simp
  have hwx : W c.t = c.f c.x := by show value ((Z s).run c.t) = _; rw [ex]; rfl
  have hwy : W c.t' = c.f c.y := by show value ((Z s).run c.t') = _; rw [ey]; rfl
  refine ⟨s, σ c.t, hσI _ ht, σ c.t', ⟨hσ.mono (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') htt, (hσI _ ht').2⟩,
    c.x / ρ, hdiv hx, c.y / ρ, hdiv hy, ?_⟩
  rw [e1]
  refine ⟨?_, ?_, ?_, a, ha1, ?_⟩
  · rw [N15_1.trace_part _ (hσI _ ht).1 (hσ.mono.monotoneOn (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') htt.le) (hσI _ ht').2.le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hσ.surj (y := y) ⟨(hσI _ ht).1.trans hy.1, hy.2.trans (hσI _ ht').2.le⟩
    have hr1 : c.t ≤ r := (hσ.mono.le_iff_le (Ico_subset_Icc_self ht) hr).1 hy.1
    have hr2 : r ≤ c.t' := (hσ.mono.le_iff_le hr (Ico_subset_Icc_self ht')).1 hy.2
    rw [hσ.run r hr]
    exact (tr_half _).2 (h.geo.up (hi r ⟨hr1, hr2⟩)).1
  · rw [hσ.run _ (Ico_subset_Icc_self ht), hrun _ ht]
    refine Eq.trans ?_ (h.cell_chart hc hρ (real_cl _)).symm
    rw [hcast, hwx]
  · rw [hσ.run _ (Ico_subset_Icc_self ht'), hrun _ ht']
    refine Eq.trans ?_ (h.cell_chart hc hρ (real_cl _)).symm
    rw [hcast, hwy]
  · rw [ha2 _ ht _ ht', hA3 _ _ h0 htt ht1]
    show _ = L (c.f (ρ * ((c.x / ρ : ℝ) : ℂ))) (c.f (ρ * ((c.y / ρ : ℝ) : ℂ))) + c.tn (ρ * ((c.x / ρ : ℝ) : ℂ)) (ρ * ((c.y / ρ : ℝ) : ℂ)) + _
    rw [hcast, hcast, ← hwx, ← hwy, add_assoc, ← hpin]
    congr 1
    exact (th_unique p1 p3 h0 htt ht1 (c.th_cont.mono fun r hr => ⟨ht'.1.trans hr.1, hr.2⟩) hth hlim).symm

end Stp

end IGBlueprint.Lib.N47_2FinLaw
