import IGBlueprint.Lib.N28_2P3Cha
import IGBlueprint.Lib.N28_2P3Fib

/-!
# Node 40.3: the reading after a landing with a general weight at the tip

`chart_off`: `N28_2P3.chart_goal` with the pole of the opening off a finite set. `reads_weight`: `N28_2P3.reads_sample` for a
force of any weight at the tip; the seed only enters through the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N28_2P2b
open IGBlueprint.Lib.N28_2P3

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N25_6Fin (tm)

/-- **A rational position of the pole** off a closed set which contains the tip but not the whole circle. -/
theorem exists_pole_off {B : Set ℝ} (hB : B.Finite) {a : ℝ} {v : ℂ} {S : Set ℂ} (hS : IsClosed S) (ha : cis a ∈ S) (hv : ‖v‖ = 1) (hvS : v ∉ S) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn ∧ (r : ℝ) ∉ B ∧ cis (a + r) ∉ S := by
  have hc0 : cis a ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖v / cis a‖ = 1 := by rw [norm_div, hv, N24_3Fin.norm_cis', div_one]
  have h1 : cis (v / cis a).arg = v / cis a := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (v / cis a)
    rw [hn, Complex.ofReal_one, one_mul] at h2
    exact h2
  have h2 : ∀ θ : ℝ, cis θ = v / cis a → cis (a + θ) = v := fun θ h => by
    rw [N24_1Fin.cis_add', h]; field_simp
  have h3 : (v / cis a).arg ≠ 0 := fun h => by
    have h4 := h2 _ h1
    rw [h, add_zero] at h4
    exact hvS (h4 ▸ ha)
  obtain ⟨θ, hθ, hθ1⟩ : ∃ θ ∈ Ioo (0 : ℝ) fullTurn, cis (a + θ) = v := by
    have hp := Real.pi_pos
    have h5 := Complex.arg_le_pi (v / cis a)
    have h6 := Complex.neg_pi_lt_arg (v / cis a)
    rcases h3.lt_or_gt with h | h
    · refine ⟨(v / cis a).arg + fullTurn, ⟨by unfold fullTurn; linarith, by linarith⟩, h2 _ ?_⟩
      rw [N24_1Fin.cis_add', h1]
      have h7 : cis fullTurn = 1 := by
        unfold cis fullTurn
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        exact Complex.exp_two_pi_mul_I
      rw [h7, mul_one]
    · exact ⟨_, ⟨h, by unfold fullTurn; linarith⟩, h2 _ h1⟩
  have hcc : Continuous fun θ : ℝ => cis (a + θ) := by unfold cis; fun_prop
  have ho : IsOpen (Ioo 0 fullTurn ∩ (fun θ : ℝ => cis (a + θ)) ⁻¹' Sᶜ) := isOpen_Ioo.inter (hS.isOpen_compl.preimage hcc)
  obtain ⟨θ', h7, h8⟩ := ((infinite_of_mem_nhds θ (ho.mem_nhds ⟨hθ, show cis (a + θ) ∉ S from hθ1 ▸ hvS⟩)).sdiff hB).nonempty
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open (ho.inter hB.isClosed.isOpen_compl) ⟨θ', h7, h8⟩
  exact ⟨r, hr.1.1, hr.2, hr.1.2⟩

/-- **The chart of a landing in the half-plane, with the pole off a finite set** -/
theorem chart_off {e : PlaneRay} {T τ : ℝ} (ρ : ℝ) (s : Side) {D : Set ℂ} {u : ℂ} {N : Nest} {A : Cap} {E : Side} {χ : ℂ → ℂ}
    (hg : e.geometricTo T) (hτ : τ < T) (hN : N.valid) (hNA : (reouter N A).valid)
    (hAN : closure (points A.inside) ⊆ Hb N.outer) (hL : Lands D (e.trace τ) u N E e.η τ χ) {B : Set ℝ} (hB : B.Finite) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn ∧ (r : ℝ) ∉ B ∧ ∃ (G : ℂ → ℂ) (β : ℂ → ℝ),
      Inlay (reouter N A) (seen D (e.trace τ) (opn ρ r s e τ)) (G Complex.I) G β ∧
      ∀ z ∈ Hb A, G z ≠ seat r ∧ phys (e.trace τ) (opn ρ r s e τ) (G z) = χ z := by
  have hK := hull_trace hg hτ.le
  have hO := hN.2.2.1
  have hA : A.valid := hNA.2.2.1
  have hmx : MapsTo χ H (ext (e.trace τ)) := fun z hz => lands_ext hg hτ hL (hL.bij.mapsTo hz)
  obtain ⟨j, hjc, hj, hj1, hjF⟩ := exists_edge hK hO hL.holo hmx hL.cont hL.wall
  have hj0 := edge_zero hg hτ hN hL hjc hj
  have hχi := Hb_inj hO hmx hL.wall hL.bij.injOn hL.inj
  have hji : InjOn j (Hb N.outer) := fun z hz w hw h => hχi hz hw (by rw [← hjF z hz, ← hjF w hw, h])
  have hreal : ∀ x ∈ Ioo N.outer.l N.outer.r, (x : ℂ) ∈ Hb N.outer := fun x hx => Or.inr ⟨x, hx, rfl⟩
  have hjp : ∀ z ∈ H, j z ∈ (N21_3.puncDisc : Set ℂ) := fun z hz => by rw [hj hz]; exact hK.J_mem (hmx hz)
  have hz0 : (0 : ℝ) ∈ {x : ℝ | (x : ℂ) ∈ closure (points A.inside)} :=
    N37_3.mem_closure_points hA (Ioo_subset_Icc_self (zero_mem_Ioo hA))
  obtain ⟨hS, hSN, x', hx', hx'A⟩ := exists_gap hAN ⟨0, hz0⟩
  have hSc : IsCompact ((fun x : ℝ => j x) '' {x : ℝ | (x : ℂ) ∈ closure (points A.inside)}) :=
    hS.image_of_continuousOn (hjc.comp Complex.continuous_ofReal.continuousOn fun x hx => hreal x (hSN hx))
  obtain ⟨r, hr, hrB, hrS⟩ := exists_pole_off hB (a := -e.U τ) (v := j x') hSc.isClosed
    ⟨0, hz0, by show j ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero, hj0]⟩ (hj1 x' hx') (by
      rintro ⟨x, hx, h⟩
      have h1 := Complex.ofReal_injective (hji (hreal x (hSN hx)) (hreal x' hx') h)
      exact hx'A (h1 ▸ hx))
  refine ⟨r, hr, hrB, ?_⟩
  set o := opn ρ r s e τ with ho
  have hz : 0 < o.z.im := seat_im r
  have hpole : o.poleImage = cis (-e.U τ + r) := pole_opn ρ hr s e τ
  have hsub : Hb A ⊆ closure (points A.inside) ∪ H := by
    rintro z (h | ⟨x, hx, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (N37_3.mem_closure_points hA (Ioo_subset_Icc_self hx))
  have hsub' : closure (points A.inside) ∪ H ⊆ Hb N.outer := union_subset hAN fun z h => Or.inl h
  -- off the pole
  have hne : ∀ z ∈ closure (points A.inside) ∪ H, j z ≠ o.poleImage := by
    intro z hz' h
    have hzN := hsub' hz'
    rcases hzN with h1 | ⟨x, hx, rfl⟩
    · have h2 := (N24_3Fin.mem_punc.1 (hjp z h1)).1
      rw [h, N24_1Fin.norm_pole hz] at h2
      exact lt_irrefl _ h2
    · rcases hz' with h1 | h1
      · exact hrS ⟨x, h1, by rw [← hpole]; exact h⟩
      · have h2 : 0 < (x : ℂ).im := h1
        simp at h2
  have hf : ∀ z ∈ closure (points A.inside) ∪ H, o.f (o.inv (j z)) = j z := fun z hz' => N24_1Fin.f_inv hz (hne z hz')
  have hphys : ∀ z ∈ closure (points A.inside) ∪ H, phys (e.trace τ) o (o.inv (j z)) = χ z := fun z hz' => by
    show F _ (o.f _) = _
    rw [hf z hz', hjF z (hsub' hz')]
  have hj00 : ∀ z ∈ Hb N.outer, j z ≠ 0 := by
    rintro z (h | ⟨x, hx, rfl⟩) h0
    · exact (N24_3Fin.mem_punc.1 (hjp z h)).2 h0
    · have := hj1 x hx; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hseat : ∀ z ∈ closure (points A.inside) ∪ H, o.inv (j z) ≠ o.z := fun z hz' h => by
    have h1 := hf z hz'
    rw [h, N24_1Fin.f_center] at h1
    exact hj00 z (hsub' hz') h1.symm
  have hd : DifferentiableOn ℂ (fun z => o.inv (j z)) H :=
    ((N27_1Fin.inv_diff o hz).comp (hK.J_diff.comp hL.holo hmx) fun z hz' => (hK.J_mem (hmx hz')).1).congr
      fun z hz' => by rw [hj hz']; rfl
  have hmH : MapsTo (fun z => o.inv (j z)) H H := fun z hz' => (N24_1Fin.f_inv_D hz (hjp z hz').1).2
  obtain ⟨β, hβ⟩ := inlay_of hNA (V := seen D (e.trace τ) o) (G := fun z => o.inv (j z)) hd
    (comp_bij hK hz hL.bij hL.base hd.continuousOn fun z hz' =>
      ⟨⟨hmH hz', hseat z (Or.inr hz')⟩, hphys z (Or.inr hz')⟩) hmH (by
        intro z hz'
        have h1 : j z - o.poleImage ≠ 0 := sub_ne_zero.2 (hne z (Or.inl hz'))
        have h2 : ContinuousWithinAt j (closure (points A.inside)) z := (hjc z (hAN hz')).mono hAN
        unfold Opening.inv
        exact ((h2.mul continuousWithinAt_const).sub continuousWithinAt_const).div (h2.sub continuousWithinAt_const) h1)
    (fun z hz' w hw h => hji (hAN hz') (hAN hw) (by
      rw [← hf z (Or.inl hz'), ← hf w (Or.inl hw)]; exact congrArg o.f h))
    (fun x hx => by
      have h1 : (x : ℂ) ∈ closure (points A.inside) := N37_3.mem_closure_points hA hx
      show (o.inv (j x)).im = 0
      rw [N24_1Fin.inv_eq o (hne _ (Or.inl h1))]
      exact N23_1.im_mob_eq_zero (N24_1Fin.norm_pole hz) (hj1 x (hSN h1)))
    (by
      show o.inv (j 0) = 0
      have h1 := N24_1Fin.f_zero hz
      rw [hj0, ← show o.f 0 = cis (-e.U τ) from h1]
      exact N24_1Fin.inv_f hz (by simp))
  exact ⟨_, β, hβ, fun z hz' => ⟨hseat z (hsub hz'), hphys z (hsub hz')⟩⟩

/-- **One sample, with any weight `m` at the tip.** The curve and the field of the interior test are the ones of a chord which the reading function reads
through the inlay `G`: then the ray after the landing is read from the field on the sheet in the chart `χ`. -/
theorem reads_weight {m : ℝ} (hm : -2 < m) {U V O : Window} {p : Seed} {l : Sheet} {e a : PlaneRay} {T τ : ℝ} {s : Side} {o : Opening}
    {W : Set ℂ} {N N' : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ} {c : ℂ} (hp : p.good) (hl0 : l.z = 0) (hl : l.over O)
    (hOU : O ≤ U) (hg : e.geometricTo T) (hτ : τ ≤ T) (ho : o.a = e.lifted p.ρ τ) (hu : o.usable N') (hN : N.valid)
    (hW : W ⊆ Hp o) (hG : Inlay N W c G β) (hχ : EqOn (fun z => phys (e.trace τ) o (G z)) χ H)
    (hα : Lift H χ α) (hO : MapsTo χ H (points O))
    (hmap : MapsTo (phys (e.trace τ) o) (closure (points N'.outer.inside)) (points O ∩ points V))
    (hin : MapsTo G (closure (points N.inner.inside))
      (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r))
    (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside)) {h : Fld U}
    (ha : a.absolute τ = e.absolute τ) (hA : Adm p V a) (hS : τ < a.exitTime V) {w : Curve × HField}
    (hs : w.1.Simple) (hc : halfChord w.1)
    (hL : landG p.q m s N ((launchOf (.one s 0 m) G β).localField N p.q w.2) =
      (launchOf (.one s 0 m) G β).segment N w.1)
    (hb : ∀ i : Side, BankVal N i ((launchOf (.one s 0 m) G β).localField N p.q w.2)
      ((Word.one s 0 m).heights p.q i.sign))
    (he : o.fromExit N' p τ (a, h) = (w.1.through N'.inner.edge.trace, restrictField N'.middle.inside w.2)) :
    ReadsIn p.q m s N G χ α (tail o a τ (a.exitTime V)) (l.field O p h) := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hN' := hu.2.1
  have hWH : W ⊆ H := hW.trans (Hp_sub o)
  set B := launchOf (.one s 0 m) G β with hB
  have hBv : B.valid N := hG.valid hN hWH (N4_6.ready_one s hm)
  have hoff : ∀ y ∈ closure (onSphere N.inner.inside), B.embed y ∉ N'.inner.edge.trace := off_edge hN hN' hin
  have hE : IsClosed N'.inner.edge.trace := (N37_3.isCompact_trace _).isClosed
  -- the ray
  have hga : a.geometricTo (a.exitTime V) := hA.2.1.1
  have htr : a.trace τ = e.trace τ := trace_of_past ha
  have hUa : a.U τ = e.U τ := by
    have h1 := congrArg (fun b : PlaneRay => b.U τ) ha
    have h2 : a.U (min τ τ) = e.U (min τ τ) := h1
    rwa [min_self] at h2
  obtain ⟨-, hlt, hedge, hclos⟩ := clock_of hga hS hz (o := o) (by rw [ho, hUa]; rfl) hN' hA.1.1
    (V := V) fun z hz' => by
      show F (a.trace τ) (o.f z) ∈ points V
      rw [htr]; exact (hmap hz').2
  obtain ⟨q, hq, hqu, hthr, hhit⟩ := tail_through hz hS (hga.2.2.2 τ hS.le).2.2.1 hlt hedge fun t ht => (hclos t ht).1
  set d := tail o a τ (a.exitTime V) with hd
  have he1 : d.through N'.inner.edge.trace = w.1.through N'.inner.edge.trace := hthr.trans (congrArg Prod.fst he)
  have hd0 : d.start = pt 0 := by
    have h1 : (d.part 0 (d.firstTime N'.inner.edge.trace)).start = (w.1.part 0 (w.1.firstTime N'.inner.edge.trace)).start :=
      congrArg Curve.start he1
    rw [N1_1J.part_start, N1_1J.part_start] at h1
    exact h1.trans hc.1
  have hdH : d.trace ⊆ closure half := by
    rw [hq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [hqu]
    refine sinv_half hz (N27_1Fin.inward_tip_spec hga ?_).1
    have hb' : 0 ≤ a.exitTime V - τ := (sub_pos.2 hS).le
    rw [Real.coe_toNNReal _ (mul_nonneg hb' u.2.1)]
    nlinarith [u.2.2]
  -- the curves
  obtain ⟨y, hy, hyE⟩ := not_disjoint_iff.1 hhit
  have h1 := seg_through hN hBv hE hoff hd0 hdH (hits_edge hN hBv hd0 hdH hy fun ⟨x, hx, hxy⟩ => hoff x hx (hxy ▸ hyE))
  have h2 := seg_through hN hBv hE hoff hc.1 hc.2.2 (hits_edge hN hBv hc.1 hc.2.2 (y := pole)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hc.2.1⟩ fun h => hBv.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN) h))
  have hseg : B.segment N d = B.segment N w.1 := by rw [← h1, he1, h2]
  obtain ⟨g1, g2⟩ := seg_good hN hBv hs hc
  -- the fields
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨κ, hκ⟩ := field_const hg hτ hp ho hu hN hW hG hmid hχ hα hl hl0 hO hOU (fun z hz' =>
    hOU (hmap (subset_closure (N4_1.middle_subset_outer hN' hz'))).1) h
  have h3 : pullAdd N'.middle.inside (phys (e.trace τ) o) (tm p e τ o N') h = restrictField N'.middle.inside w.2 :=
    (Seat.read_eq (x' := (a, h)) ha hg hτ).symm.trans (congrArg Prod.snd he)
  have h4 : B.localField N p.q w.2 = shift (coordField N.middle.inside χ α (chi p.q) (l.field O p h)) κ := by
    rw [← hκ, h3]
    exact (N14_1.coordField_restrict_ambient (N4_1.inside_le_hWin hN'.2.1) (chi p.q) (hG.holo.mono hM)
      (hG.bij.injOn.mono hM) hmid (hG.lift.1.mono hM) w.2).symm
  show (B.segment N d).Simple ∧ (B.segment N d).finish ∈ N.inner.edge.trace ∧ ∃ κ : ℝ, _
  rw [hseg]
  refine ⟨g1, g2, κ, ?_, ?_⟩
  · intro i
    rw [← h4]; exact hb i
  · rw [← h4, hL]
    exact hseg.symm

end IGBlueprint.Lib.N40_3Fin
