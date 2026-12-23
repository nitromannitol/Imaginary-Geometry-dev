import IGBlueprint.Lib.N57_2FinCel

/-!
# Node 57.2: valid data of a late disk give valid data of its image

`cell_tr`: the statement. The steps are the same, the chart is the chart followed by the lifted chart of the cut and a dilation, and the field is the
field of the cell for the field after the cut, dilated.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N47_2FinLaw (dil_mem dil_memH isOpen_H cl_iff dense_plane)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

local notation "I" => unitInterval

theorem exch_half {p : Sph} : exchange p ∈ half ↔ p ∈ half := by
  have key : ∀ p ∈ half, exchange p ∈ half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [N59_2Fin.exchange_of_ne (H_ne hz)]; exact ⟨_, neg_inv_mem hz, rfl⟩
  exact ⟨fun h => by have := key _ h; rwa [N3_2.exchange_exchange] at this, key p⟩

theorem out_half {v : ℂ} (hv : v ∈ H) {p : Sph} (hp : p ∈ half) : coverOut v p ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [coverOut_pt hv hz]; exact ⟨_, neg_inv_mem (gi_mem hv hz), rfl⟩

/-- Real points of the cover lie over the boundary. -/
theorem out_front {v : ℂ} (hv : v ∈ H) {w : ℝ} : coverOut v (wp w) ∈ frontier half := by
  set q : ℂ := cis (2 * v.arg) * Complex.exp (Complex.I * w) with hq
  have hq1 : ‖q‖ = 1 := by rw [hq, norm_mul, ncis, one_mul, N23_1Fin.norm_exp_I_mul]; simp
  have e : coverOut v (wp w) = exchange (diskToHalf v (pt q)) := by
    show exchange (diskToHalf v (coverDisk v (wp w))) = _
    rw [cover_wp]
  rw [e, frontier, N1_2.isRegion_half.1.interior_eq]
  refine ⟨N17_2Raw.mapsTo_exchange (dth_mem hv hq1.le), fun h => ?_⟩
  obtain ⟨z, hz, h1⟩ := exch_half.1 h
  have h2 := dth_hd hv (show 0 ≤ z.im from le_of_lt hz)
  have h3 := OnePoint.coe_injective (N36_2Fin.inj_toHalf hv (h2.trans h1))
  have h4 := norm_hd_lt hv hz
  rw [h3, hq1] at h4; exact lt_irrefl _ h4

theorem bank_dil_eq {f : SphereMap} {a : ℝ} (ha : 0 < a) (s : Side) : bank (f ∘ dilation a) s = bank f s := by
  refine Subset.antisymm (bank_dil ha (fun x _ => rfl) s) (bank_dil (inv_pos.2 ha) (fun x _ => ?_) s)
  show f x = f (dilation a (dilation a⁻¹ x))
  congr 1
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt z = pt (a * ((a⁻¹ : ℝ) * z))
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

variable {K : ℝ} {c : OneCut} {Z Z' B : BankPair} {C : Chamber}

/-- The first label in a disk is in the disk. -/
theorem label_mem {U : Region} (hU : IsOpen U) (hne : (U ∩ half).Nonempty) : pt (planeList (sInf {i | pt (planeList i) ∈ U})) ∈ U := by
  obtain ⟨_, h1, ⟨z, hz, rfl⟩⟩ := hne
  obtain ⟨i, hi⟩ := dense_plane.exists_mem_open (hU.preimage OnePoint.continuous_coe) ⟨z, h1⟩
  exact Nat.sInf_mem (s := {i | pt (planeList i) ∈ U}) ⟨i, hi⟩

/-- **Valid data go over.** -/
theorem cell_tr (hK : narrow K) (h : Loc c Z Z' B) (hC : C ∈ B.disks) {d' : RoundCell} (hd : d'.coverValid K .bare c.v Z' C) (w : Word) :
    ∃ (d : RoundCell) (a : ℝ) (ha : 0 < a), d.coverValid K w c.u Z (C.image (Ph c.r.W c.t)) ∧ d.b = d'.b ∧ (d.projected c.u).genuine c.u = ∅ ∧
      d.f = Ph c.r.W c.t ∘ d'.f ∘ dilation a ∧
      ∀ g, d.coverField K c.u g = dilField (inv_pos.2 (inv_pos.2 ha)) (d'.coverField K c.v (c.field K g)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hfit, -, ⟨hT, -, hG⟩, hin, hq⟩ := hd
  have hv := h.cu.u
  have hv' := h.cu.v_mem
  have D := h.dch hC hfit
  obtain ⟨Y, hY⟩ := h.pre
  set φ := Ph c.r.W c.t with hφ
  have hfB : B.fits C d'.f := ⟨hfit.1, fun s => by rw [hfit.2 s, h.acr' C hC s]⟩
  have hf1 := fits_img hY h.emb hC hfB
  -- the label
  have hU2 : (C.image φ).U = φ '' C.U := rfl
  have hUo : IsOpen (C.image φ).U := hf1.1.1.1.1.2.1.1
  have hUi : C.U = d'.f '' half := (N38_1Fin.frontier_strip hfit.1).2.2
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  have hlab := label_mem hUo (by
    refine ⟨φ (d'.f (pt Complex.I)), ⟨_, hUi ▸ ⟨_, ⟨_, hI, rfl⟩, rfl⟩, rfl⟩, Ph_half h.gen (D.up ⟨_, hI, rfl⟩)⟩)
  set j := sInf {i | pt (planeList i) ∈ (C.image φ).U} with hj
  obtain ⟨_, hp, e1⟩ := (hlab : _ ∈ φ '' C.U)
  rw [hUi] at hp
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hp
  have hy0 := H_ne hy
  set a := ‖y‖ with haDef
  have ha : 0 < a := norm_pos_iff.2 hy0
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_sig h.gen (T := c.t)
  have hS : Sg c.r.W c.t S := ⟨s1, s2, s3, s4⟩
  set d := dTr c S d' a with hdd
  have hTd := dTr_turn h hS D ha hT
  have hco := dTr_coord (S := S) h D ha
  have hDm := D.mapsF
  have hcoH : ∀ z ∈ H, localCoord d.f z = pz c.r.W c.t (localCoord d'.f (a * z)) := fun z hz => (hco z (subset_closure hz)).1
  have hdil := N47_2FinLaw.conf_dil ha
  have hdD : DifferentiableOn ℂ (localCoord d.f) H :=
    ((pz_diff h.gen).comp (D.diff.comp hdil.hol hdil.maps) fun z hz => hDm (hdil.maps hz)).congr hcoH
  have hdf : Dch B C d'.f (localCoord d'.f) := D
  have hstrip : StripChart d.f (C.image φ).U (C.image φ).leave (C.image φ).enter := N47_2FinLaw.strip_dil hf1.1 ha
  have hdi : InjOn (localCoord d.f) H := fun z hz w hw e => by
    have e2 : d.f (pt z) = d.f (pt w) := by
      rw [(hco z (subset_closure hz)).2, (hco w (subset_closure hw)).2, ← hcoH z hz, ← hcoH w hw, e]
    exact OnePoint.coe_injective (hstrip.2 (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) e2)
  -- no original interval
  have g1 : (d'.projected c.v).genuine c.v = ∅ := genuine_empty hK hin fun p => chart_count hv' D.inj p
  have g2 : (d.projected c.u).genuine c.u = ∅ := by
    refine genuine_tr (d' := d'.projected c.v) (u' := c.v) ha g1 fun x hx => ?_
    have hx' : coverOut c.u (φ (d'.f (realPt (a * x)))) ∈ frontier half := by
      have : dilation a (realPt x) = realPt (a * x) := by unfold realPt; rw [dil_pt]; push_cast; rfl
      rw [← this]; exact hx
    show coverOut c.v (d'.f (realPt (a * x))) ∈ frontier half
    have hr : ((a * x : ℝ) : ℂ) ∈ closure H := cl_iff.2 (by simp)
    have hm := D.mem _ hr
    have he := D.eq _ hr
    set ζ := localCoord d'.f ((a * x : ℝ) : ℂ) with hζ
    have him := h.dom.im _ hm
    have hzz : ζ.im = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) him
      have h3 : coverOut c.u (φ (pt ζ)) ∈ half := out_half hv (Ph_half h.gen ⟨ζ, hlt, rfl⟩)
      rw [show d'.f (realPt (a * x)) = pt ζ from he] at hx'
      rw [frontier, N1_2.isRegion_half.1.interior_eq] at hx'
      exact hx'.2 h3
    have hwr : wc (pt ζ) = ((-(ζ.re)⁻¹ : ℝ) : ℂ) := by
      rw [N59_2Fin.wc_pt hm.1]
      conv_lhs => rw [show ζ = (ζ.re : ℂ) from Complex.ext rfl (by simp [hzz])]
      push_cast; rfl
    rw [show d'.f (realPt (a * x)) = pt ζ from he, ← wp_wc (x := pt ζ) (fun e => hm.1 (OnePoint.coe_injective e)), hwr]
    exact out_front hv'
  -- the angles
  have harg := dTr_arg h hS D ha hT
  have hpa := proj_arg hdD hdi hTd c.u
  have hpa' := proj_arg D.diff (D.injF.mono subset_closure) hT c.v
  have hinj' : InjOn (fun z => gi c.v (localCoord d'.f z)) H := fun z hz w' hw' e => by
    have m1 := hDm hz
    have m2 := hDm hw'
    have e2 : coverIn c.v (d'.f (pt z)) = coverIn c.v (d'.f (pt w')) := by
      rw [D.eq _ (subset_closure hz), D.eq _ (subset_closure hw'), coverIn_pt m1, coverIn_pt m2]; exact congrArg pt e
    have e3 : coverDisk c.v (d'.f (pt z)) = coverDisk c.v (d'.f (pt w')) := N36_2Fin.inj_toHalf hv' e2
    have mU : ∀ z ∈ H, d'.f (pt z) ∈ C.U := fun z hz => hUi ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact OnePoint.coe_injective (D.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w', hw', rfl⟩) (h.inj C hC (mU z hz) (mU w' hw') e3))
  have hCht : Cht c.v d' (localCoord d'.f) := ⟨fun z hz => D.eq z (subset_closure hz), hDm, D.diff, hinj'⟩
  obtain ⟨k1, k2, k3⟩ := field_tr hK0 h.cu h.gen h.start (d := d) hCht ha (fun z hz => rfl) (θ := d'.arg) hpa' hq.1 fun z hz => by
    rw [hpa z hz, harg z hz, hcoH z hz]
  refine ⟨d, a, ha, ⟨⟨hstrip, fun s => ?_⟩, ⟨(((a⁻¹ : ℝ) : ℂ)) * y, dil_memH (inv_pos.2 ha) hy, ?_, ?_⟩, ⟨hTd, ?_, fun s => ?_⟩, inh_tr hin rfl g1 g2, k2, fun z hz => ?_⟩,
    rfl, g2, rfl, k3⟩
  · rw [h.acr C hC s, ← hf1.2 s]
    exact bank_dil_eq (f := φ ∘ d'.f) ha s
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 ha).le]; exact inv_mul_cancel₀ ha.ne'
  · show φ (d'.f (pt (a * ((a⁻¹ : ℝ) * y)))) = _
    rw [show (a:ℂ) * (((a⁻¹ : ℝ) : ℂ) * y) = y by push_cast; field_simp]
    exact e1
  · exact (turn_arg hdD hdi (N27_3Fin.pairLift_mono hTd subset_closure)).1
  · -- the secants from the target
    obtain ⟨a₀, h0⟩ := start_exists (h.arc s)
    obtain ⟨a', h0', hG'⟩ := hG s
    obtain ⟨b, hb, hBt, τ, t1, t2, t3, t4, t5⟩ := h.clk s
    refine ⟨a₀, h0, fun t ht u hu x hx y hy ex ey => ?_⟩
    -- the points on the bank of the later path
    have key : ∀ x ∈ s.ray, ∃ r ∈ Ioc 0 b, (Z' s).run r = d'.f (realPt (a * x)) := fun x hx => by
      have h1 : d'.f (realPt (a * x)) ∈ (B s).trace := by
        refine across_sub hC (open_sub _ ?_)
        rw [← hfB.2 s]
        refine ⟨_, ⟨a * x, ?_, rfl⟩, by push_cast; rfl⟩
        have : 0 < s.sign * x := hx
        show 0 < s.sign * (a * x); nlinarith
      rw [hBt] at h1
      obtain ⟨r, hr, e⟩ := h1
      refine ⟨r, ⟨hr.1.lt_of_ne fun e0 => ?_, hr.2⟩, e⟩
      have hr' : ((a * x : ℝ) : ℂ) ∈ closure H := cl_iff.2 (by simp)
      have hm := D.mem _ hr'
      have he : d'.f (realPt (a * x)) = pt _ := D.eq _ hr'
      rw [← e0, (h.arc' s).zero] at e
      exact hm.1 (OnePoint.coe_injective (e.trans he)).symm
    have trs : ∀ x : ℝ, d.f (realPt x) = φ (d'.f (realPt (a * x))) := fun x => by
      show φ (d'.f (dilation a (realPt x))) = _
      congr 2; unfold realPt; rw [dil_pt]; push_cast; rfl
    obtain ⟨r₁, hr₁, f₁⟩ := key x hx
    obtain ⟨r₂, hr₂, f₂⟩ := key y hy
    have i₁ : r₁ ∈ Icc 0 b := ⟨hr₁.1.le, hr₁.2⟩
    have i₂ : r₂ ∈ Icc 0 b := ⟨hr₂.1.le, hr₂.2⟩
    have hi := (h.arc s).simple
    have q1 : τ r₁ = t := hi ⟨(t4 _ i₁).1, (t4 _ i₁).2.le⟩ ⟨ht.1, ht.2.le⟩ (by rw [t5 _ i₁, f₁, ex, trs])
    have q2 : τ r₂ = u := hi ⟨(t4 _ i₂).1, (t4 _ i₂).2.le⟩ ⟨ht.1.trans hu.1.le, hu.2.le⟩ (by rw [t5 _ i₂, f₂, ey, trs])
    have hlt : r₁ < r₂ := (t2.lt_iff_lt i₁ i₂).1 (by rw [q1, q2]; exact hu.1)
    have hbv : ∀ r ∈ Ioc 0 b, (Z' s).run r ∈ B.closed ∧ (Z' s).run r ≠ pt 0 := fun r hr =>
      ⟨walk_closed s (hBt ▸ ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩), fun e => by
        have := (h.arc' s).simple ⟨hr.1.le, hr.2.trans hb.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans (h.arc' s).zero.symm)
        exact hr.1.ne' this⟩
    have hsame := start_same h.gen hS (h.arc s) (h.arc' s) h.dom hb.2 t1 t2 t3 (fun u hu => (t4 u hu).2) (fun u hu => (h.mem (hbv u hu).1 (hbv u hu).2).1)
      (fun u hu => by
        obtain ⟨m1, m2⟩ := h.mem (hbv u hu).1 (hbv u hu).2
        rw [t5 u ⟨hu.1.le, hu.2⟩, ← m2, Ph_pt' m1.1 (h.dom.ph _ m1)]; rfl) h0 h0' hr₁.1 hlt hr₂.2
    have hg := hG' r₁ ⟨hr₁.1.le, hr₁.2.trans_lt hb.2⟩ r₂ ⟨hlt, hr₂.2.trans_lt hb.2⟩ (a * x) (by have : 0 < s.sign * x := hx; show 0 < s.sign * (a * x); nlinarith)
      (a * y) (by have : 0 < s.sign * y := hy; show 0 < s.sign * (a * y); nlinarith) f₁ f₂
    rw [q1, q2] at hsame
    rw [hsame, hg, f₁, f₂]
    show _ = d'.turn (a * x) (a * y) + sgp c.r.W c.t S (localCoord d'.f (a * x)) (localCoord d'.f (a * y)) + _
    have hv1 : ∀ x : ℝ, value (d'.f (realPt (a * x))) = localCoord d'.f (a * x) := fun x => by
      show value (d'.f (pt ((a * x : ℝ) : ℂ))) = value (d'.f (pt ((a:ℂ) * x))); push_cast; rfl
    rw [hv1, hv1]; push_cast; ring
  · -- the angle of the projected chart
    have hzF : localCoord d.f z ∈ H := by rw [hcoH z hz]; exact pz_mem h.gen (hDm (hdil.maps hz))
    have hL1 := (turn_arg hdD hdi (N27_3Fin.pairLift_mono hTd subset_closure)).1.2 z hz
    have hL2 := (N59_2Fin.lift_cover hv).2 _ hzF
    have e2 : localCoord ((d.projected c.u).chart c.u) =ᶠ[𝓝 z] localCoord (coverOut c.u) ∘ localCoord d.f := by
      filter_upwards [isOpen_H.mem_nhds hz] with x hx
      show value (coverOut c.u (d.f (pt x))) = value (coverOut c.u (pt (localCoord d.f x)))
      rw [(hco x (subset_closure hx)).2, (hco x (subset_closure hx)).1]
    have dd : DifferentiableAt ℂ (localCoord (coverOut c.u)) (localCoord d.f z) := by
      by_contra hn
      exact hL2.1 (deriv_zero_of_not_differentiableAt hn)
    rw [hpa z hz, e2.deriv_eq, deriv_comp z dd (hdD.differentiableAt (isOpen_H.mem_nhds hz)), add_comm]
    exact N49_1Fin.ArgOf.mul' hL2 hL1

end IGBlueprint.Lib.N57_2Fin
