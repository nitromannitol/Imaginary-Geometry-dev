import IGBlueprint.Lib.N72_7FinCccWin
import IGBlueprint.Lib.N72_7FinCccPth
import IGBlueprint.Lib.N72_7FinCcf

/-!
# Node 72.7, `CcpCut`: one rational time

`mix_cond`: `Acn.mix_full` with a condition on the past which need not be measurable. `cut_v`: at a fixed time the path to an allowed time is an initial part of the chord to the last mark, the
word is legal and clean, `Q` holds, and near the corner the field is the field of the disc, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 ae_all used72)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_7Fin.Ccf (phc adc)
open IGBlueprint.Lib.N72_7Fin.Abf (marked_strength)

section Mix

variable {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure Ω} [IsFiniteMeasure ν] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

/-- **From each parameter to the mixture**, with a condition `P` on the past. (ADAPTED COPY of `Acn.mix_full`.) -/
theorem mix_cond [Nonempty Y] (h : Given ν F G K) {a : X → A} (ha : Measurable a) {φ : X × Y → B} (hφ : Measurable φ) (η : Kernel A B) [IsMarkovKernel η]
    {D : Set X} (hD : MeasurableSet D) {Q : Set (A × B)} (hQ : NullMeasurableSet Q (((ν.map F).restrict D).map a ⊗ₘ η)) {P : X → Prop}
    (hf : ∀ z ∈ D, P z → ∀ᵐ g ∂η (a z), (a z, g) ∈ Q) (hac : ∀ z ∈ D, (K z).map (fun y => φ (z, y)) ≪ η (a z)) :
    ∀ᵐ x ∂ν, F x ∈ D → P (F x) → (a (F x), φ (F x, G x)) ∈ Q := by
  set μ := ((ν.map F).restrict D).map a with hμ
  set m := μ ⊗ₘ η with hm
  obtain ⟨T, hTQ, hTm, hTe⟩ := hQ.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ t ∂μ, ∀ᵐ g ∂η t, ((t, g) ∈ T ↔ (t, g) ∈ Q) := Measure.ae_ae_of_ae_compProd (hTe.mem_iff)
  have h2 : ∀ᵐ z ∂(ν.map F).restrict D, P z → η (a z) (Prod.mk (a z) ⁻¹' Tᶜ) = 0 := by
    filter_upwards [ae_of_ae_map ha.aemeasurable h1, ae_restrict_mem hD] with z b1 b2 b0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [b1, hf z b2 b0] with g c1 c2 c3
    exact c3 (c1.2 c2)
  have h3 : ∀ᵐ x ∂ν, F x ∈ D → P (F x) → η (a (F x)) (Prod.mk (a (F x)) ⁻¹' Tᶜ) = 0 := ae_of_ae_map h.1 ((ae_restrict_iff' hD).1 h2)
  have hE : MeasurableSet {q : X × Y | (a q.1, φ q) ∈ Tᶜ} := ((ha.comp measurable_fst).prodMk hφ) hTm.compl
  filter_upwards [h3, mix_miss h hE] with x b1 b2 hx hP
  have b3 : K (F x) (Prod.mk (F x) ⁻¹' {q : X × Y | (a q.1, φ q) ∈ Tᶜ}) = 0 := by
    have hs : MeasurableSet (Prod.mk (a (F x)) ⁻¹' Tᶜ) := measurable_prodMk_left hTm.compl
    have b4 := hac _ hx (b1 hx hP)
    rwa [Measure.map_apply (show Measurable fun y => φ (F x, y) from hφ.comp measurable_prodMk_left) hs] at b4
  exact hTQ (not_not.1 (b2 b3))

end Mix

variable {p : ConeProfile} {h ρ : ℝ}

/-- The point and the scale of the last mark. -/
def pr (p : ConeProfile) (e : ℝ) (b : CircleWord) : ℝ × ℝ := (gp (px (Ccf.lst p b) e b.w), gp (pc (Ccf.lst p b) e b.w))

theorem pr_meas (p : ConeProfile) (e : ℝ) : Measurable (pr p e) := by
  have h1 : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have h2 : Measurable (Ccf.lst p) := N40_2Rep.measurable_pl _
  refine (gp_meas.comp ?_).prodMk (gp_meas.comp ?_)
  · unfold px; fun_prop
  · unfold pc; fun_prop

theorem ta_meas (p : ConeProfile) : Measurable fun b : CircleWord => tp (Ccf.lst p b) b.w := by
  have h1 : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have h2 : Measurable (Ccf.lst p) := N40_2Rep.measurable_pl _
  unfold tp; fun_prop

/-- The word of the chord to the last mark. -/
def wl (p : ConeProfile) (e : ℝ) (b : CircleWord) : Word := ws p.K (pr p e b).1 (pr p e b).2 (opb b e).word

theorem wl_meas (p : ConeProfile) (e : ℝ) : Measurable (wl p e) := by
  have h1 : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have h2 : Measurable (Ccf.lst p) := N40_2Rep.measurable_pl _
  have h3 : Measurable fun b : CircleWord => px (Ccf.lst p b) e b.w := by unfold px; fun_prop
  have h4 : Measurable fun b : CircleWord => pc (Ccf.lst p b) e b.w := by unfold pc; fun_prop
  exact (Acs.ws_meas p.K).comp ((opb_meas e).prodMk (h3.prodMk h4))

/-- What the chord gives at the time `s`. -/
def Got (p : ConeProfile) (h ρ : ℝ) (Q : Set ((Word × ℝ) × HField)) (b : CircleWord) (x : DiskPair) (A : ℝ) (s : ℝ≥0) : Prop :=
  ∃ (w : Word) (g : HField), w.legal ∧ CorClean p h w ρ (tp A b.w) ∧ ((w, tp A b.w), g) ∈ Q ∧ Gt ρ (tp A b.w) ∧ (crd p.K w g).trace ⊆ closure half ∧
    (∃ σ ∈ Icc (0 : ℝ) 1, x.1.arc s = ((crd p.K w g).part 0 σ).map (circ A (tp A b.w) ∘ exchange)) ∧
    ∃ c : ℝ, rcw (dual p.K) ρ (tp A b.w) (centeredOut (dual p.K) g) = shift (pullAdd capWin (phc A ρ) (adc p A ρ) (-x.2)) c

/-- The field of the chord to the last mark. -/
def gl (p : ConeProfile) (e : ℝ) (b : CircleWord) (g : HField) : HField := sw p.K (pr p e b).1 (pr p e b).2 g

theorem gl_meas {e : ℝ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {Φ : CircleWord × Y → HField} (hΦ : Measurable Φ) {β : X → CircleWord} (hβ : Measurable β) :
    Measurable fun q : X × Y => gl p e (β q.1) (Φ (β q.1, q.2)) := by
  have h1 : Measurable fun q : X × Y => Φ (β q.1, q.2) := hΦ.comp ((hβ.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  have h3 : Measurable (Ccf.lst p) := N40_2Rep.measurable_pl _
  have h4 : Measurable fun b : CircleWord => px (Ccf.lst p b) e b.w := by unfold px; fun_prop
  have h5 : Measurable fun b : CircleWord => pc (Ccf.lst p b) e b.w := by unfold pc; fun_prop
  have h6 : Measurable fun q : X × Y => px (Ccf.lst p (β q.1)) e (β q.1).w := h4.comp (hβ.comp measurable_fst)
  have h7 : Measurable fun q : X × Y => pc (Ccf.lst p (β q.1)) e (β q.1).w := h5.comp (hβ.comp measurable_fst)
  have h8 := (sw_meas p.K).comp (h1.prodMk (h6.prodMk h7))
  unfold gl pr
  simp only [Function.comp_def] at h8
  exact h8

/-- The law of the field is dominated. -/
theorem gl_dom (hp : Fit p) {e : ℝ} {b : CircleWord} (l1 : (opb b e).word.legal) (l2 : (wl p e b).legal) {m : Measure DiskPair} {φ : DiskPair → HField} (mb : Measurable φ)
    (h : m.map φ ≪ (opb b e).word.field p.K) : m.map (fun r => gl p e b (φ r)) ≪ (wl p e b).field p.K := by
  have x0 : 0 < (pr p e b).1 := gp_pos _
  have c0 : 0 < (pr p e b).2 := gp_pos _
  have ms : Measurable (gl p e b) := sw_one (K := p.K) x0 c0
  have h1 : (wl p e b).field p.K = ((opb b e).word.field p.K).map (gl p e b) := ((Acs.swStep p.K hp.1.1).1 _ _ _ l1 x0 c0 l2).symm
  have h2 : m.map (fun r => gl p e b (φ r)) = (m.map φ).map (gl p e b) := (Measure.map_map ms mb).symm
  rw [h1, h2]; exact h.map ms

section One

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → X} {G : Ω → DiskPair} {β : X → CircleWord}
  {e : ℝ} {Φ : CircleWord × DiskField → HField} {V : Set CircleWord}

/-- **`Q` in one window.** -/
theorem q_one (hp : Fit p) {Q : Set ((Word × ℝ) × HField)} (hQ : Wide p.K Q) (hf : ∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q)
    (hβ : Measurable β) (hg : Given ν F G (fun z => diskK p.K (-p.b) p.C (β z))) (mΦ : Measurable Φ) (mV : MeasurableSet V)
    (hV : ∀ b ∈ V, (opb b e).word.legal ∧ (diskK p.K (-p.b) p.C b).map (fun r => Φ (b, r.2)) ≪ (opb b e).word.field p.K) :
    ∀ᵐ x ∂ν, β (F x) ∈ V ∧ (wl p e (β (F x))).legal → CorClean p h (wl p e (β (F x))) ρ (tp (Ccf.lst p (β (F x))) (β (F x)).w) →
      ((wl p e (β (F x)), tp (Ccf.lst p (β (F x))) (β (F x)).w), gl p e (β (F x)) (Φ (β (F x), (G x).2))) ∈ Q := by
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  have mD : MeasurableSet {z | β z ∈ V ∧ (wl p e (β z)).legal} := (hβ mV).inter (((wl_meas p e).comp hβ) N72_4Fin.Use.measurable_legal)
  have ma : Measurable fun z : X => (wl p e (β z), tp (Ccf.lst p (β z)) (β z).w) := ((wl_meas p e).comp hβ).prodMk ((ta_meas p).comp hβ)
  have mψ : Measurable fun q : X × DiskPair => gl p e (β q.1) (Φ (β q.1, q.2.2)) :=
    gl_meas (Y := DiskPair) (Φ := fun q => Φ (q.1, q.2.2)) (mΦ.comp (measurable_fst.prodMk measurable_snd.snd)) hβ
  refine mix_cond (Q := Q) hg ma mψ (N40_1Fin.fk p.K Prod.fst measurable_fst) mD (hQ _ inferInstance ?_)
    (P := fun z : X => CorClean p h (wl p e (β z)) ρ (tp (Ccf.lst p (β z)) (β z).w)) (fun z hz hC => hf _ _ hz.2 hC)
    fun z hz => gl_dom hp (hV _ hz.1).1 hz.2 (φ := fun r => Φ (β z, r.2)) (mΦ.comp (measurable_const.prodMk measurable_snd)) (hV _ hz.1).2
  refine (ae_map_iff ma.aemeasurable (measurable_fst N72_4Fin.Use.measurable_legal)).2 ?_
  filter_upwards [ae_restrict_mem mD] with z hz
  exact hz.2

/-- **The change of the target in one window.** -/
theorem t_one (hp : Fit p) (hβ : Measurable β) (hg : Given ν F G (fun z => diskK p.K (-p.b) p.C (β z))) (mΦ : Measurable Φ) (mV : MeasurableSet V)
    (hV : ∀ b ∈ V, (opb b e).word.legal ∧ (diskK p.K (-p.b) p.C b).map (fun r => Φ (b, r.2)) ≪ (opb b e).word.field p.K) :
    ∀ᵐ x ∂ν, β (F x) ∈ V ∧ (wl p e (β (F x))).legal → Turns p.K (((opb (β (F x)) e).word, pr p e (β (F x))), Φ (β (F x), (G x).2)) := by
  have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
  have mD : MeasurableSet {z | β z ∈ V ∧ (wl p e (β z)).legal} := (hβ mV).inter (((wl_meas p e).comp hβ) N72_4Fin.Use.measurable_legal)
  have ma : Measurable fun z : X => ((opb (β z) e).word, pr p e (β z)) := ((opb_meas e).comp hβ).prodMk ((pr_meas p e).comp hβ)
  have mφ : Measurable fun q : X × DiskPair => Φ (β q.1, q.2.2) := mΦ.comp ((hβ.comp measurable_fst).prodMk measurable_snd.snd)
  refine mix_ae (Q := {q | Turns p.K q}) hg ma mφ (N40_1Fin.fk p.K Prod.fst measurable_fst) mD ((Acs.swStep p.K hp.1.1).2 _ _ _ inferInstance ma ?_) fun z hz => (hV _ hz.1).2
  filter_upwards [ae_restrict_mem mD] with z hz
  exact ⟨(hV _ hz.1).1, gp_pos _, gp_pos _, hz.2⟩

end One

/-- **One window, no probability.** -/
theorem got_of (hp : Fit p) (hc : p.c = crit p.K) (h0 : 0 < ρ) (h1 : ρ < 1) {Q : Set ((Word × ℝ) × HField)} {e A : ℝ} {b : CircleWord} {y : DiskPair} {g : HField} {s : ℝ≥0}
    (eA : A = Ccf.lst p b) (hh : h = beta p + lam p.K * cS A b) (hF : CFar p A ρ e b) (hS : Sees p.K A e b y.1 s g) (hfl : FldAt p A ρ e b y.2 g)
    (hq : (wl p e b).legal → CorClean p h (wl p e b) ρ (tp (Ccf.lst p b) b.w) → ((wl p e b, tp (Ccf.lst p b) b.w), gl p e b g) ∈ Q)
    (ht : (wl p e b).legal → Turns p.K (((opb b e).word, pr p e b), g)) : Got p h ρ Q b y A s := by
  obtain ⟨σ, hσ, e1, hit⟩ := hS
  have epr : pr p e b = (px A e b.w, pc A e b.w) := by
    unfold pr; rw [← eA, gp_eq (px_pos hp h0 hF), gp_eq (pc_pos hp h0 hF)]
  have ewl : wl p e b = wf p.K A e b := by unfold wl; rw [epr]; rfl
  have egl : gl p e b g = sw p.K (px A e b.w) (pc A e b.w) g := by unfold gl; rw [epr]
  have l2 := (legal_cor hp h0 hF).2
  have hcl := clean_cor hp hc h0 h1 hF hh
  rw [ewl, egl, ← eA] at hq
  rw [ewl, epr] at ht
  obtain ⟨t1, t2, t3⟩ := ht l2
  obtain ⟨σ', hσ', e2⟩ := t3 σ hσ hit
  obtain ⟨g1, g2⟩ := fld_cor hp h0 h1 hF hfl
  have e3 := path_eq h0 (dum_far hp h0 hF) t1 t2 hσ hσ' e2
  exact ⟨wf p.K A e b, _, l2, hcl, hq l2 hcl, g1, t2, ⟨σ', hσ', e1.trans e3⟩, g2⟩

/-- **For a random word.** -/
theorem cut_mix (hp : Fit p) (hc : p.c = crit p.K) (h0 : 0 < ρ) (h1 : ρ < 1) {Q : Set ((Word × ℝ) × HField)} (hQ : Wide p.K Q)
    (hf : ∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q)
    {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} (hP : IsProbabilityMeasure ν) {F : Ω → X} {G : Ω → DiskPair} {β : X → CircleWord} (hβ : Measurable β)
    (hg : Given ν F G (fun z => diskK p.K (-p.b) p.C (β z))) :
    ∀ᵐ x ∂ν, ∀ A, A = Ccf.lst p (β (F x)) → CWd p A ρ (β (F x)) → h = beta p + lam p.K * cS A (β (F x)) → ∀ s, Live (G x).1 (β (F x)).w A ρ s →
      (∀ s' < s, cis A ∉ (G x).1.trace s') → Got p h ρ Q (β (F x)) (G x) A s := by
  obtain ⟨e, Φ, V, mΦ, mV, hV, hW⟩ := win_all hp
  filter_upwards [hW _ _ ν F G β hP hβ hg, ae_all_iff.2 fun n => q_one hp hQ hf hβ hg (mΦ n) (mV n) (hV n), ae_all_iff.2 fun n => t_one hp hβ hg (mΦ n) (mV n) (hV n)]
    with x b1 b2 b3 A eA hWd hh s hl hno
  obtain ⟨n, hv, hF, hS, hfl⟩ := b1 A ρ h0 h1 hWd s hl hno
  exact got_of hp hc h0 h1 eA hh hF hS hfl (fun l => b2 n ⟨hv, l⟩) fun l => b3 n ⟨hv, l⟩

/-- **At a fixed time.** -/
theorem cut_v (hp : Fit p) (hc : p.c = crit p.K) (h0 : 0 < ρ) (h1 : ρ < 1) {Q : Set ((Word × ℝ) × HField)} (hQ : Wide p.K Q)
    (hf : ∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) (v : ℝ≥0) :
    ∀ᵐ x ∂markedLaw p, ∀ A, A = Ccf.lst p (x.1.atCut (markedWord p) v) → CWd p A ρ (x.1.atCut (markedWord p) v) →
      h = beta p + lam p.K * cS A (x.1.atCut (markedWord p) v) → ∀ s, Live (x.1.rest v) (x.1.W v) A ρ s → (∀ s' < s, cis A ∉ (x.1.rest v).trace s') →
        Got p h ρ Q (x.1.atCut (markedWord p) v) (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) A s := by
  obtain ⟨M, hda⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec p.K (-p.b) p.C (hK0 hp)) (N72_3Fin.marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := hda.given _ (N21_2Fin.recordStop_const v)
  rw [marked_strength] at hg
  exact cut_mix hp hc h0 h1 hQ hf (N72_4Fin.prob_marked hp) (X := Ccf.Rd3) (F := fun x : DiskPair => x.1.record (markedWord p) v)
    (G := fun x => (x.1.rest v, x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) (β := fun z => z.2.2) measurable_snd.snd hg

end IGBlueprint.Lib.N72_7Fin.Ccc
