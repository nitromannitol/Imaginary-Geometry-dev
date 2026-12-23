import IGBlueprint.Lib.N50_2FinIhb
import IGBlueprint.Lib.N50_2FinIcn
import IGBlueprint.Lib.N50_2FinLkd

/-!
# Node 50.2, `InnStep`: the good fields

`Ign`: the properties of a field which the step `InnStep` uses. On a good field with a clean host, the driver, the depths and the field read from the field with
the exchanged colours are those of the host; the driver is read from the cut (`Ign.drv_same`). `ign_ae`: almost every field is good. `inn_swp`: the exchange
of the colours carries the law with the first label visited first to the law with the second label visited first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw swp inR lawR inR_null enc dcd meas_enc meas_dcd dcd_enc Codd walls_codd flp)
open IGBlueprint.Lib.N48_2Fin (Env AA gG Fh PE EE kap)
open IGBlueprint.Lib.N63_1Fin (Dep wd hostStep depths)

variable {K : ℝ}

/-- The good fields of the step. -/
structure Ign (K : ℝ) (E : Set ((Side → ℝ) × HField)) (b : ℕ) (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j a : ℕ)
    (h : PlaneField) : Prop where
  inn : h ∈ inR (dual K) (z i) (z j)
  hub : Ihb K b q L' R' z L R i j a h
  ci : Codd (wls (L i h) (R i h))
  cj : Codd (wls (L j h) (R j h))
  ci' : Codd (N34_5Fin.wal L' R' b (swp (dual K) h))
  cj' : Codd (N34_5Fin.wal L' R' a (swp (dual K) h))
  idt : (hst K z L R h i j).clean → ∃ T, Idt (cut (hst K z L R h i j)) (stage (hst K z L R h i j)) T
  dep : (hst K z L R h i j).clean → Dep (depth (hst K z L R h i j))
  typ : (hst K z L R h i j).clean → (depth (hst K z L R h i j), field (hst K z L R h i j)) ∈ E

namespace Ign
variable {E : Set ((Side → ℝ) × HField)} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {i j a b : ℕ} {h h' : PlaneField}

theorem cut_eq (g : Ign K E b q L' R' z L R i j a h) : AA K (plainFill K) b q L' R' a b (swp (dual K) h) = cut (hst K z L R h i j) := (g.hub.cut g.inn).symm
theorem fld_eq (g : Ign K E b q L' R' z L R i j a h) : gG K b q L' R' a (swp (dual K) h) = (hst K z L R h i j).v := (g.hub.fld g.inn).symm

theorem drv (g : Ign K E b q L' R' z L R i j a h) : wdr K (plainFill K) b q L' R' a b (swp (dual K) h) = driver (hst K z L R h i j) := by
  show (criticalStage K (gG K b q L' R' a (swp (dual K) h))).W ((AA K (plainFill K) b q L' R' a b (swp (dual K) h)).halfCut.cap 1) = _
  rw [g.cut_eq, g.fld_eq]; rfl

theorem dpt (g : Ign K E b q L' R' z L R i j a h) : edr K (plainFill K) b q L' R' a b (swp (dual K) h) = depth (hst K z L R h i j) := funext fun s => by
  show (AA K (plainFill K) b q L' R' a b (swp (dual K) h)).endImage s - wdr K (plainFill K) b q L' R' a b (swp (dual K) h) = _
  rw [g.cut_eq, g.drv]; rfl

theorem fie (g : Ign K E b q L' R' z L R i j a h) : fdr K (plainFill K) b q L' R' a b (swp (dual K) h) = field (hst K z L R h i j) := by
  show moveField hWin ((wdr K (plainFill K) b q L' R' a b (swp (dual K) h) : ℝ) : ℂ) 0
    (-(-(AA K (plainFill K) b q L' R' a b (swp (dual K) h)).hydroField K (gG K b q L' R' a (swp (dual K) h)))) = _
  rw [neg_neg, g.cut_eq, g.drv, g.fld_eq]; rfl

/-- A clean host is read from the walls. -/
theorem cln (g' : Ign K E b q L' R' z L R i j a h') (e : wls (L i h) (R i h) = wls (L i h') (R i h'))
    (hc : (hst K z L R h i j).clean) : (hst K z L R h' i j).clean := by
  refine ⟨g'.hub.ord.1 g'.inn, ?_⟩
  have h1 := hc.2
  change (diskAt (dual K) (wls (L i h) (R i h)) .right (z j - z i)).cleanUpper (dual K) (z i) (wls (L i h) (R i h)) at h1
  show (diskAt (dual K) (wls (L i h') (R i h')) .right (z j - z i)).cleanUpper (dual K) (z i) (wls (L i h') (R i h'))
  rwa [← e]

/-- The driver of a clean host is read from the cut. -/
theorem drv_same (g : Ign K E b q L' R' z L R i j a h) (g' : Ign K E b q L' R' z L R i j a h') (hc : (hst K z L R h i j).clean)
    (hc' : (hst K z L R h' i j).clean) (e : cut (hst K z L R h i j) = cut (hst K z L R h' i j)) :
    driver (hst K z L R h i j) = driver (hst K z L R h' i j) := by
  obtain ⟨T, I⟩ := g.idt hc
  obtain ⟨T', I'⟩ := g'.idt hc'
  have h1 : Host.τ (hst K z L R h i j) = T := I.fits.cap
  have h2 : Host.τ (hst K z L R h' i j) = T' := I'.fits.cap
  rw [← e] at I'
  show (stage _).W (Host.τ _) = (stage _).W (Host.τ _)
  rw [h1, h2]
  exact (idt_drv I I').2

end Ign

theorem inn_enc {w w' : Walls} (h : Codd w) (h' : Codd w') (e : enc w = enc w') : w = w' := by
  rw [← dcd_enc h, ← dcd_enc h', e]

/-- **Almost every field is good.** -/
theorem ign_ae (I : Inp) (hK : narrow K) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) {i j : ℕ} {E : Set ((Side → ℝ) × HField)}
    (hE : MeasurableSet E) (hE' : ∀ e, Dep e → ∀ᵐ g ∂(wd K e).field K, (e, g) ∈ E)
    {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} (V : Env K (plainFill K) F q L' R') {a b : ℕ}
    (ha : q a = z j) (hb : q b = z i)
    (e1 : L i =ᵐ[plaw (sd (dual K))] L' b) (e2 : R i =ᵐ[plaw (sd (dual K))] R' b) (e3 : L j =ᵐ[plaw (sd (dual K))] L' a)
    (e4 : R j =ᵐ[plaw (sd (dual K))] R' a) : ∀ᵐ h ∂lawR (dual K) (z i) (z j), Ign K E b q L' R' z L R i j a h := by
  have B := V.base b
  have hm := (N48_3Fin.mp_swp V).quasiMeasurePreserving
  filter_upwards [ae_restrict_mem₀ (inR_null (flw hK.1) (hR.two i) (z j)), ae_restrict_of_ae (ihb_ae V ha hb e1 e2 e3 e4),
    ae_restrict_of_ae B.geo, ae_restrict_of_ae (hm.ae B.geo), ae_restrict_of_ae e1, ae_restrict_of_ae e2, ae_restrict_of_ae e3, ae_restrict_of_ae e4,
    ae_restrict_of_ae (idt_ae I hK hR), ae_restrict_of_ae (resStep I K z L R hK hR),
    ae_restrict_of_ae (hostStep I K z L R hK hR E (fun μ _ => hE.nullMeasurableSet) hE')] with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  refine ⟨a1, a2, ?_, ?_, walls_codd (L := (L' · (swp (dual K) h))) (R := (R' · (swp (dual K) h))) a4 b,
    walls_codd (L := (L' · (swp (dual K) h))) (R := (R' · (swp (dual K) h))) a4 a, a9 i j, fun hc => depths (a10 i j hc), a11 i j⟩
  · rw [a5, a6]; exact walls_codd (L := (L' · h)) (R := (R' · h)) a3 b
  · rw [a7, a8]; exact walls_codd (L := (L' · h)) (R := (R' · h)) a3 a

/-- The exchange of the colours carries the law with the first label visited first to the law with the second label visited first. -/
theorem inn_swp {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} (V : Env K (plainFill K) F q L' R')
    {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {i j a b : ℕ} (h : ∀ᵐ h ∂plaw (sd (dual K)), Ihb K b q L' R' z L R i j a h) :
    MeasurePreserving (swp (dual K)) (lawR (dual K) (z i) (z j)) (PE K b q L' R' a b) := by
  have hm := N48_3Fin.mp_swp V
  have hN := V.ee_null b a b
  obtain ⟨S, s1, s2, s3⟩ := hN.exists_measurable_superset_ae_eq
  have h1 := hm.restrict_preimage s2
  have h2 : PE K b q L' R' a b = (plaw (sd (dual K))).restrict S := Measure.restrict_congr_set s3.symm
  have h3 : lawR (dual K) (z i) (z j) = (plaw (sd (dual K))).restrict (swp (dual K) ⁻¹' S) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [h, hm.quasiMeasurePreserving.ae s3] with x x1 x2
    have x3 : swp (dual K) x ∈ S ↔ swp (dual K) x ∈ EE K b q L' R' a b := iff_of_eq x2
    exact propext (x1.iff.trans x3.symm)
  rw [h2, h3]; exact h1

end IGBlueprint.Lib.N50_2Fin
