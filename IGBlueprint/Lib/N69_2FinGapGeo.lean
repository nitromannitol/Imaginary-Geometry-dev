import IGBlueprint.Lib.N69_2FinGapCel
import IGBlueprint.Lib.N69_2FinGapFun
import IGBlueprint.Lib.N69_2FinFld
import IGBlueprint.Lib.N47_2FinLawFit
import IGBlueprint.Lib.N47_2FinLawAct
import IGBlueprint.Lib.N64_2FinTyp

/-!
# Node 69.2, `GapStep`: the cell of the lifted band for a cell of a copy

`word_back`: the inner word of the outward data of a word `v` is `v`, for the law of the field. `part_disk`: a disk of a part of the band is a disk of the band.
`celF u a i Ψ c`: the round cell of the lifted band for the code `c` of a cell of the copy `i`. **`celF_cel`**: it is a cell (`Cel`), its field is the field `c.act`
of the copy (`celF_field`), and its chart over the cover depends only on the record of the landing (`celF_rh`, `celF_ah`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel)
open IGBlueprint.Lib.N47_2Fin (Pre gaps pre_of_ordered contact_on)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest simple_move gi coverOut_pt gi_mem neg_inv_mem neg_inv_inv)
open IGBlueprint.Lib.N66_3Fin (rh ah)
open IGBlueprint.Lib.N47_4Fin (pre_mapS)

variable {K : ℝ} {v : Word}

/-- **The inner word of the outward data of a word.** -/
theorem word_back (hK : 4 < K) (hv : v.legal) (hf : ∀ s r, 0 ≤ r → v.cum s r ≤ crit K) :
    ((v.outerSteps K).innerWord K).legal ∧ (∀ s r, 0 ≤ r → ((v.outerSteps K).innerWord K).cum s r ≤ crit K) ∧
      ((v.outerSteps K).innerWord K).field K = v.field K := by
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have hb := N47_2Fin.outerSteps_valid K v
  obtain ⟨h1, h2⟩ := N49_5Fin.fill_of_bd hK0 hb fun s x hx hn => by
    have k2 := N47_2Fin.outer_value (K := K) hv.1 hx hn
    have k4 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
    have h3 : 0 ≤ |x|⁻¹ := inv_nonneg.2 (abs_nonneg x)
    have h4 := hv.2 s.opp _ h3
    have h5 := hf s.opp _ h3
    rw [k2, k4]
    constructor <;> nlinarith
  refine ⟨h1, h2, ?_⟩
  have h3 := N47_2FinLaw.paired_same hK hb hv.1 one_pos fun x _ _ _ => by rw [one_mul]
  have h4 := congrArg (Measure.map Prod.snd) h3
  have one : ∀ {a : ℝ} (ha : 0 < a), a = 1 → ∀ g, InteractingSLE.Sec7.Lemma725RefFull.dilField ha g = g := fun ha e g => by
    subst e; exact N47_2FinLaw.dilField_one ha g
  have e : (fun p : Curve × HField => (p.1.map (dilation (1:ℝ)⁻¹), InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 one_pos) p.2)) = id := by
    funext p
    have : dilation (1 : ℝ)⁻¹ = id := by
      funext q
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (((1:ℝ)⁻¹ : ℝ) * z) = pt z; simp
    show (p.1.map (dilation (1:ℝ)⁻¹), _) = p
    rw [this, N1_1.map_id, one (inv_pos.2 one_pos) inv_one]
  rw [e, Measure.map_id, N37_3.paired_snd hK0 hv.1, N37_3.paired_snd hK0 h1.1] at h4
  exact h4

/-- **A disk of a part of the band.** -/
theorem part_disk {Z T : BankPair} {G : Set Chamber} {X Y : Curve} {x y : Sph} (h : Z.ordered X) (p : Pre T G Y)
    (hT : ∀ s, (Z s).precedes x y ∧ T s = (Z s).between x y) {C : Chamber} (hC : C ∈ G) :
    C ∈ Z.disks ∧ ∀ f, T.fits C f → Z.fits C f := by
  have hs : ∀ s, (Z s).Simple := fun s => ((pre_of_ordered h).walk s).1
  have hne : x ≠ y := fun e => by
    have h1 := (p.walk .left).1
    have h2 : (T .left).trace = {x} := by
      rw [(hT .left).2, ← e]
      unfold Curve.between
      rw [N15_1.trace_part _ (ftm _ _).1 le_rfl (ftm _ _).2, Icc_self, image_singleton, N47_2Fin.first_run (hT .left).1.1]
    have h3 := N47_2Fin.run_mem (T .left) (t := 0) ⟨le_rfl, zero_le_one⟩
    have h4 := N47_2Fin.run_mem (T .left) (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [h2] at h3 h4
    exact zero_ne_one (h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans h4.symm))
  have hlt : ∀ s, (Z s).firstTime {x} < (Z s).firstTime {y} := fun s =>
    (hT s).1.2.2.lt_of_ne fun e => hne (by rw [← N47_2Fin.first_run (hT s).1.1, e, N47_2Fin.first_run (hT s).1.2.1])
  have hR : ∀ s, ∃ σ, Rest (Z s) (T s) ((Z s).firstTime {x}) ((Z s).firstTime {y}) σ := fun s => by
    rw [(hT s).2]
    exact exists_rest (simple_move (hs s)) (ftm _ _) (ftm _ _) (hlt s)
  choose σ hσ using hR
  have hsub : ∀ s, (T s).trace ⊆ (Z s).trace := fun s => (hσ s).trace_sub
  have hprec : ∀ s, ∀ {w z}, w ∈ (T s).trace → z ∈ (T s).trace → ((T s).precedes w z ↔ (Z s).precedes w z) := fun s w z hw hz =>
    (hσ s).prec (hsub s hw) ((hσ s).first_mem (hs s) hw) (hsub s hz) ((hσ s).first_mem (hs s) hz)
  have hcon : T.contacts ⊆ Z.contacts := fun w hw => ⟨hsub _ hw.1, hsub _ hw.2⟩
  have hac : ∀ s, T.across C s = Z.across C s := fun s => by
    have h1 := contact_on s (p.fit hC).1
    have h2 := contact_on s (p.fit hC).2.1
    exact (hσ s).between (hsub s h2) ((hσ s).first_mem (hs s) h2) (hsub s h1) ((hσ s).first_mem (hs s) h1) ((hprec s h2 h1).1 ((p.fit hC).2.2.1 s)).2.2
  have hf : ∀ f, T.fits C f → Z.fits C f := fun f hf => ⟨hf.1, fun s => by rw [← hac]; exact hf.2 s⟩
  obtain ⟨h1, h2, h3, f, hff⟩ := p.fit hC
  exact ⟨⟨hcon h1, hcon h2, fun s => (hprec s (contact_on s h2) (contact_on s h1)).1 (h3 s), f, hf f hff⟩, hf⟩

/-! ### The cell -/

variable {a : Arrival} {i n : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {c : Cod} {p : Word × ℝ}

/-- The chart of the slit in the coordinate of the copy, with its lift. -/
def ga (a : Arrival) (i : ℕ) : ℂ → ℂ := hf a.stem ∘ localCoord (Rm a i)
def be (a : Arrival) (i : ℕ) (z : ℂ) : ℝ := a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z

/-- **The round cell for a code.** -/
def celF (u : ℂ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (c : Cod) : RoundCell :=
  ⟨outF a i Ψ ∘ c.sp, fun z _ => be a i (c.f z) + c.ar z - coverArgument (localCoord (outF a i Ψ ∘ c.sp) z), c.v.outerSteps K⟩

/-- Its chart over the cover, with the path from `0` to the pole, and the lift. -/
def roF (a : Arrival) (i : ℕ) (c : Cod) (z : ℂ) : ℂ := -(ga a i (c.f (-z⁻¹)))⁻¹
def alF (a : Arrival) (i : ℕ) (c : Cod) (z : ℂ) : ℝ := (be a i (c.f (-z⁻¹)) + c.ar (-z⁻¹)) + 2 * (roF a i c z).arg - 2 * z.arg

theorem celF_arg (z : ℂ) : ((celF (K := K) u a i Ψ c).projected u).arg z = be a i (c.f z) + c.ar z := by
  show limUnder (𝓝[≠] z) (fun _ : ℂ => be a i (c.f z) + c.ar z - coverArgument (localCoord (outF a i Ψ ∘ c.sp) z) + coverArgument (localCoord (outF a i Ψ ∘ c.sp) z)) = _
  rw [sub_add_cancel]
  exact tendsto_const_nhds.limUnder_eq

section Cell

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) {L R : Curve}
include hz hg

theorem ga_conf : Conf (ga a i) := Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))

theorem celF_chart (hU : Unfold u a S l Ψ) (hc : Rel K p L R n c) {z : ℂ} (hz' : z ∈ H) :
    ((celF (K := K) u a i Ψ c).projected u).chart u (pt z) = pt (ga a i (c.f z)) := by
  have h1 : c.f z ∈ H := hc.up z hz'
  show coverOut u (chtV a i Ψ (exchange (c.sp (pt z)))) = _
  rw [hc.val z (subset_closure hz'), cht_out hg hU (subset_closure ⟨_, h1, rfl⟩), ((Rm_mob hg).at h1).1, hz.f_pt (le_of_lt ((Rm_mob hg).at h1).2)]
  rfl

theorem celF_lift (hU : Unfold u a S l Ψ) (hc : Rel K p L R n c) :
    Lift H (localCoord (((celF (K := K) u a i Ψ c).projected u).chart u)) ((celF (K := K) u a i Ψ c).projected u).arg := by
  have h1 := N6_4Fin.lift_comp QuantumZipper.isOpen_H (ga_conf hz hg).hol hc.hol (fun z hz' => hc.up z hz') (slit_arg hz hg) hc.diag.1
  have e1 : ((celF (K := K) u a i Ψ c).projected u).arg = fun z => be a i (c.f z) + c.ar z := funext celF_arg
  rw [e1]
  exact N6_4Fin.lift_congr h1 fun z hz' => by
    show value (((celF (K := K) u a i Ψ c).projected u).chart u (pt z)) = _
    rw [celF_chart hz hg hU hc hz']; rfl

/-- **The field of the cell is the field of the copy.** -/
theorem celF_field (hk : a.k = dual K) {g : HField} (hh : a.h = centeredOut (dual K) g) (hU : Unfold u a S l Ψ) (hc : Rel K p L R n c) :
    (celF (K := K) u a i Ψ c).coverField K u g = c.act K (ofV a i) := by
  have cG := ga_conf hz hg
  have cc : Conf c.f := ⟨hc.hol, hc.geom.ginj.mono subset_closure, fun z hz' => hc.up z hz'⟩
  have hb : ContinuousOn (fun z => -chi a.k * be a i z) H := continuousOn_const.mul (beta_cont hz hg)
  have ha : ContinuousOn (fun z => -chi a.k * c.ar z) H := continuousOn_const.mul hc.diag.1.1
  have e1 : ofV a i = pullAdd hWin (ga a i) (fun z => -chi a.k * be a i z) a.h := out_plain hz hg
  show signedIn (dual K) (coordField hWin (localCoord (((celF (K := K) u a i Ψ c).projected u).chart u)) ((celF (K := K) u a i Ψ c).projected u).arg (chi (dual K))
    (centeredOut (dual K) g)) = signedIn (dual K) (coordField hWin c.f c.ar (chi (dual K)) (ofV a i))
  rw [e1, ← hh, ← hk]
  unfold coordField
  rw [N42_1Fin.Conf.pullAdd_comp cG cc hb ha]
  congr 1
  refine N42_1Fin.pullAdd_congr (fun z hz' => ?_) (fun z _ => ?_) _
  · show value (((celF (K := K) u a i Ψ c).projected u).chart u (pt z)) = _
    rw [celF_chart hz hg hU hc hz']; rfl
  · show -chi a.k * ((celF (K := K) u a i Ψ c).projected u).arg z = _
    rw [celF_arg]; ring

/-- The chart over the cover depends on the record only. -/
theorem celF_rh (hu : u ∈ H) (hU : Unfold u a S l Ψ) (hc : Rel K p L R n c) (h : N57_2Fin.Cht u (celF (K := K) u a i Ψ c) (localCoord (celF (K := K) u a i Ψ c).f)) :
    EqOn (rh (celF (K := K) u a i Ψ c) u) (roF a i c) H := fun z hz' => by
  have h1 := neg_inv_mem hz'
  have h2 := celF_chart (K := K) hz hg hU hc h1
  have h3 : ((celF (K := K) u a i Ψ c).projected u).chart u (pt (-z⁻¹)) = coverOut u ((celF (K := K) u a i Ψ c).f (pt (-z⁻¹))) := rfl
  rw [h3, h.eq _ h1, coverOut_pt hu (h.maps h1)] at h2
  have h4 := OnePoint.coe_injective h2
  show gi u (localCoord (celF (K := K) u a i Ψ c).f (-z⁻¹)) = -(ga a i (c.f (-z⁻¹)))⁻¹
  rw [← h4, neg_inv_inv]

theorem celF_ah (hu : u ∈ H) (hU : Unfold u a S l Ψ) (hc : Rel K p L R n c) (h : N57_2Fin.Cht u (celF (K := K) u a i Ψ c) (localCoord (celF (K := K) u a i Ψ c).f)) :
    EqOn (ah (celF (K := K) u a i Ψ c) u) (alF a i c) H := fun z hz' => by
  unfold ah alF
  rw [celF_arg, celF_rh hz hg hu hU hc h hz']

end Cell

/-- **The disk of the lifted band and its cell.** -/
theorem celF_cel (hK : 4 < K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ)
    (hT : N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)) {Z : BankPair} {X : Curve} (hZ : Z.ordered X) (hB : BankAt K a i Ψ Z)
    (hc : Rel K p (wlkV K a i .left) (wlkV K a i .right) n c) (hD : c.cham ∈ gaps (wlkV K a i)) :
    c.cham.image (outF a i Ψ) ∈ Z.disks ∧ Cel K u Z (c.cham.image (outF a i Ψ)) (celF (K := K) u a i Ψ c) := by
  obtain ⟨hp, hcl⟩ := own_pre hT
  have hE := own_emb hg hU hT
  have hm := pre_mapS hp hE
  have hD' : c.cham.image (outF a i Ψ) ∈ (fun C : Chamber => C.image (outF a i Ψ)) '' gaps (wlkV K a i) := mem_image_of_mem _ hD
  obtain ⟨k1, k2⟩ := part_disk hZ hm (x := chtV a i Ψ pole) (y := chtV a i Ψ (pt 0)) (fun s => ⟨(hB s).1, (hB s).2⟩) hD'
  have hs : StripChart (celF (K := K) u a i Ψ c).f (c.cham.image (outF a i Ψ)).U (c.cham.image (outF a i Ψ)).leave (c.cham.image (outF a i Ψ)).enter :=
    hE.strip _ hD hc.geom.strip
  obtain ⟨-, -, -, f₁, h1, h2⟩ := hm.fit hD'
  have hpo : pole ∉ (c.cham.image (outF a i Ψ)).U := by
    rintro ⟨x, hx, e⟩
    have h3 : outF a i Ψ x ∈ half := region_sub hU ((outF_strip hg hU).1.1.1.2.2.1.mapsTo ((N47_2Fin.gap_sub hD).1 hx))
    rw [e] at h3; exact N17_2Comp.pole_not_mem_half h3
  obtain ⟨b, hb, he⟩ := N17_2Chart.stripChart_unique hpo hs h1
  have hfit : BankPair.fits ((wlkV K a i).projected (outF a i Ψ)) (c.cham.image (outF a i Ψ)) (celF (K := K) u a i Ψ c).f := by
    refine ⟨hs, fun s => ?_⟩
    rw [← h2 s]
    have h3 : ∀ x : ℝ, (celF (K := K) u a i Ψ c).f (realPt x) = f₁ (realPt (b * x)) := fun x => by
      rw [he (N47_2Fin.real_cl x)]; exact congrArg f₁ (N17_1Fin.dilation_real b x)
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨realPt (b * x), ⟨b * x, ?_, rfl⟩, (h3 x).symm⟩
      have hx' : 0 < s.sign * x := hx
      show 0 < s.sign * (b * x)
      rw [mul_left_comm]; exact mul_pos hb hx'
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨realPt (x / b), ⟨x / b, ?_, rfl⟩, by rw [h3, mul_div_cancel₀ _ hb.ne']⟩
      have hx' : 0 < s.sign * x := hx
      show 0 < s.sign * (x / b)
      rw [← mul_div_assoc]; exact div_pos hx' hb
  obtain ⟨w1, w2, -⟩ := word_back hK hc.leg hc.fil
  exact ⟨k1, k2 _ hfit, celF_lift hz hg hU hc, w1, w2⟩

end IGBlueprint.Lib.N69_2Fin
