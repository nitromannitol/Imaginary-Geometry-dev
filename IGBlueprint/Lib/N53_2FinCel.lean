import IGBlueprint.Lib.N53_2FinDefs
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.N53_1FinInt

/-!
# Node 53.2: the cuts in all sections

`Flank.congr`: a flank depends only on the values on the closed half plane. `cell_of`: the facts `Cell` for a marked cut, from a path through the lenses of its
section and the almost sure facts on its chord. `cellStep : CellStep`: almost surely for all cuts of all sections at once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk pk_injective)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N48_6Fin (Sct crd_shf)

/-- A flank depends only on the values on the closed half plane. -/
theorem Flank.congr {U : Window} {A P : ℝ → ℂ} {T : Set ℂ} {l h : ℝ} {F F' : ℂ → ℂ} {s₀ s₁ : ℝ}
    (k : Flank U A P T l h F (fun t => F t) s₀ s₁) (e : ∀ z : ℂ, 0 ≤ z.im → F' z = F z) : Flank U A P T l h F' (fun t => F' t) s₀ s₁ := by
  have eH : ∀ z ∈ H, F' z = F z := fun z hz => e z (le_of_lt hz)
  have eR : ∀ t : ℝ, F' t = F t := fun t => e t (by simp)
  have eI : ∀ x ρ, F' '' (H ∩ Metric.ball x ρ) = F '' (H ∩ Metric.ball x ρ) := fun x ρ => image_congr fun z hz => eH z hz.1
  exact
    { lt := k.lt
      diff := k.diff.congr eH
      inj := fun z hz w hw h => k.inj hz hw (by rwa [eH z hz, eH w hw] at h)
      dom := fun z hz => by rw [eH z hz]; exact k.dom z hz
      up := fun z hz => by rw [eH z hz]; exact k.up z hz
      down := fun z hz => by rw [eH z hz]; exact k.down z hz
      tend := fun t ht => by
        simp only [eR]
        exact (k.tend t ht).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (eH z hz).symm)
      mem := fun t ht => by simp only [eR]; exact k.mem t ht
      left := by simp only [eR]; exact k.left
      right := by simp only [eR]; exact k.right
      nearA := fun ρ hρ => by rw [eI]; exact k.nearA ρ hρ
      nearP := fun ρ hρ => by rw [eI]; exact k.nearP ρ hρ }

variable {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ}

/-- The points of the past in the packed plane. -/
theorem pas_pts (S : ℝ → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {R : Set Sph} (hR : R = (fun q => pt (stp S q)) '' Icc 0 r) :
    (∀ z : ℂ, pt (pk z) ∈ R ↔ z ∈ Pas S r) ∧ pt 1 ∈ R ∧ pt (-1) ∉ R ∧ ∀ x ∈ R, x = pt (-1) ∨ x = pt 1 ∨ ∃ z, x = pt (pk z) := by
  subst hR
  refine ⟨fun z => ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, OnePoint.coe_injective e⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, congrArg pt e⟩⟩,
    ⟨0, ⟨le_rfl, hr.1.le⟩, by simp only [stp_zero]⟩, ?_, ?_⟩
  · rintro ⟨q, hq, e⟩
    have e' : stp S q = -1 := OnePoint.coe_injective e
    rcases hq.1.eq_or_lt with h | h
    · rw [← h, stp_zero] at e'; norm_num at e'
    · rw [stp_mid S ⟨h, hq.2.trans_lt hr.2⟩] at e'
      exact N29_5Fin.neg_one_notMem_Diam (e' ▸ N29_5Fin.pk_mem _)
  · rintro x ⟨q, hq, rfl⟩
    rcases hq.1.eq_or_lt with h | h
    · right; left; rw [← h]; simp only [stp_zero]
    · exact .inr (.inr ⟨_, by simp only [stp_mid S ⟨h, hq.2.trans_lt hr.2⟩]; rfl⟩)

/-- **The facts on one marked cut.** -/
theorem cell_of {G : HGraph} (c : ThinCut) (hK : narrow c.K) (hq : c.p.q = dual c.K) (hsh : sectorShape c.K c.p c.d)
    (R : Run (wallLines c.p c.d).1 (wallLines c.p c.d).2 T (crd c.K c.p c.h) φ S)
    (hT : ∀ l ∈ T, l.occupied c.p c.d ∧ l.scaled) (hlow : c.X = strip S) (hv : N53_1Fin.valid G c) (C : CCut c.cut (driver c)) :
    ∃ T l h, Cell c (N53_1Fin.dom G c) T l h := by
  obtain ⟨h1, h2, -, -, h3, -, -, -, -, h4, h5, -⟩ := hv
  obtain ⟨l, hl, e1, e2, e3, e4⟩ := raw_tr c hsh R hT hlow h1 h2 hq h3
  have hlv := h1.1.1
  have hcp : IsCompact (closure (points c.l.dom)) := (hsh.2.2.2.2.2.2 hK.2).2 _ h1.1.2.1
  have hcut : c.cut = (crd c.K c.p c.h l).part 0 c.stop := by rw [← e3]; rfl
  have hlog : ∀ z : ℂ, 0 ≤ z.im → c.C (c.cut.hydroChart (pt z)) = pt (pk (Fl c.l c.cut z)) := fun z hz =>
    ((lens_point hlv hcp (exch_closure (hyd_cl C hz))).1).symm
  have heq : ∀ z : ℂ, 0 ≤ z.im → Fl c.l c.cut z = Fl l c.cut z := fun z hz => by
    show unpack _ = unpack _
    rw [e2 (exch_closure (hyd_cl C hz))]
  have hO : ∀ z ∈ H, Fl c.l c.cut z ∈ Om (N53_1Fin.dom G c) := fun z hz => by
    have k1 : N48_2Fin.Fc c.cut z ∈ c.cut.halfCut.exterior 1 := C.cut.conf.2.mapsTo hz
    have k2 : Complex.exp (Fl c.l c.cut z) ∈ c.V := by
      refine ⟨_, k1, ?_⟩
      show value (expPacked (c.C (pt (N48_2Fin.Fc c.cut z)))) = _
      rw [← C.chart z (le_of_lt hz), hlog z (le_of_lt hz), N34_5FinPrj.expPacked_pk]; rfl
    rw [h4] at k2
    exact k2.2
  have hstop := sig_mem (φ l c.stop)
  obtain ⟨p1, p2, p3, p4⟩ := pas_pts S hstop e4
  have C' : CCut ((crd c.K c.p c.h l).part 0 c.stop) (driver c) := hcut ▸ C
  obtain ⟨l₀, h₀, r1, r2⟩ := strip_data R hl h3 C' (U := N53_1Fin.dom G c) fun z hz => by
    rw [← hcut, ← heq z (le_of_lt hz)]; exact hO z hz
  rw [← hcut] at r2
  refine ⟨_, l₀, h₀, r1, r2.congr heq, dom_of (c := c.raw.map expPacked) (fun z => ?_) h5, C, hlog, p1, p2, p3, p4⟩
  rw [exp_mem p4]
  exact exists_congr fun n => (p1 _).symm

/-- **The cuts in all sections.** -/
theorem cellStep : CellStep := by
  intro K G p hK hp
  filter_upwards [N48_6Fin.realStep K p hK hp, N53_1Fin.cells_ae hK hp (ccut_ae hK)] with x a1 a2 n u hv
  obtain ⟨T, hT, F⟩ := a1.fam hK
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ F
  obtain ⟨h1, h2⟩ := a1.shf n
  have hsh := shape_shf a1.shape h1 h2
  have R' := R.deck (B' := crd K p (shift x.rep (n * p.r))) h1 h2 fun l hl => crd_shf a1.shape (hT l hl).1 n x.rep
  have hT' : ∀ l ∈ {l | dl l (-n) ∈ T}, l.occupied p (sectorWalls p (shift x.rep (n * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := n).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  obtain ⟨q1, q2⟩ := concat_of hsh R' hT'
  have hlow : lowStrip K p (shift x.rep (n * p.r)) = strip fun s => deck n (S s) := q2 _ (Classical.epsilon_spec ⟨_, q1⟩)
  exact cell_of ⟨K, p, shift x.rep (n * p.r), u⟩ hK hp.2.1 hsh R' hT' hlow hv (a2 n _ hv.1 hv.2.1 _ hv.2.2.2.2.1)

end IGBlueprint.Lib.N53_2Fin
