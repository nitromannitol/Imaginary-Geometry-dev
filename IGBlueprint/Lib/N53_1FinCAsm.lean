import IGBlueprint.Lib.N53_1FinCCor
import IGBlueprint.Lib.N53_1FinCOff
import IGBlueprint.Lib.N53_1FinEEra
import IGBlueprint.Lib.N53_2FinCut

/-!
# Node 53.1: step `CutStep`

`cfg_ae`: almost surely the filling path and the strip path go through the same cells, in all sections. `cutStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ pair_ae)

variable {K : ℝ} {G : HGraph} {p : Seed}

theorem cut_crit (hK : narrow K) : ∀ᵐ g ∂JJ K, ∀ t ∈ Ioo (0:ℝ) 1, N48_2Fin.Cut ((graphPath K (criticalPair K) g).part 0 t) :=
  (N53_2Fin.ccut_ae hK).mono fun _ h t ht => (h t ht).cut

/-- **The two paths go through the same cells**, in all sections of the field. -/
theorem cfg_ae (H : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∃ S, Lay K G p x.rep S ∧ ∀ n : ℤ, ∃ T φ ψ S' q,
    Cfg K G p (shift x.rep (n * p.r)) T φ ψ (fun s => deck n (S s)) S' q := by
  filter_upwards [fil_ae H hp, cells_ae H.narrow hp (prj_pair H), cells_ae H.narrow hp (pair_ae H.narrow H.fill),
    cells_ae H.narrow hp H.clos.1, cells_ae H.narrow hp (cut_crit H.narrow)] with x a1 a2 a3 a4 a5
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have hF' : N48_6Fin.Fam (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2 T (crd K p x.rep) :=
    ⟨hF.str, hF.inc, hF.all, hF.one, hF.cpt, fun l hl => a1.chd l (hT l hl).1 (hT l hl).2⟩
  obtain ⟨ψ, S', R'⟩ := N48_6Fin.pathStep _ _ _ _ hF'
  refine ⟨S, lay_of a1 hT R, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := a1.shf n
  have hs := shape_shf a1.shape h1 h2
  have hT' : ∀ l ∈ {l | dl l (-n) ∈ T}, l.occupied p (sectorWalls p (shift x.rep (n * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := n).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  have hc : ∀ l : Lens, crd K p (shift x.rep (n * p.r)) l = graphPath K (criticalPair K) (l.signedGap p (shift x.rep (n * p.r))) := fun l => by
    unfold crd Lens.signedGap; rw [hp.2.1]
  choose! q hq using fun l (hl : l ∈ {l | dl l (-n) ∈ T}) => a2 n l (hT' l hl).1 (hT' l hl).2
  refine ⟨_, _, _, _, q, hs, hp.2.1, ⟨⟨R.deck h1 h2 fun l hl => cel_shf a1.shape (hT l hl).1 n x.rep,
    R'.deck h1 h2 fun l hl => N48_6Fin.crd_shf a1.shape (hT l hl).1 n x.rep, fun l hl => (hq l hl).mono, fun l hl => (hq l hl).img⟩,
    hs.2.2.2.1, fun l hl => ?_, fun l hl => (a3 n l (hT' l hl).1 (hT' l hl).2).2.2.1, fun l hl => (a3 n l (hT' l hl).1 (hT' l hl).2).2.2.2⟩,
    hT', (N48_6Fin.stg_of a1.toSct hT R').eq n, fun l hl => (a4 n l (hT' l hl).1 (hT' l hl).2).2.2.2, fun l hl t ht => ?_⟩
  · rw [hc]; exact hq l hl
  · rw [hc]; exact a5 n l (hT' l hl).1 (hT' l hl).2 t ht

/-- **Step `CutStep`.** -/
theorem cutStep : CutStep := by
  intro K G p v H hp hv
  filter_upwards [cfg_ae H hp, off_ae H.narrow hp hv, off_cells H.narrow hp v, N48_6Fin.realStep K p H.narrow hp] with x ⟨S, hL, hC⟩ a2 a3 a4 n j c hu
  obtain ⟨T, φ, ψ, S', q, C⟩ := hC n
  obtain ⟨h1, h2⟩ := a4.shf n
  have ho : Off p v (sectorWalls p (shift x.rep (n * p.r))) := a2.1.shf h1 h2
  have ev : Complex.exp (deck j v.log) = v := by rw [exp_deck', Complex.exp_log hv]
  refine C.spec hu (fun y hy => ?_) (fun l hl hs w hw e => a3 n l hl hs w hw (e.trans ev)) ?_
  · have h3 := hL.closed n (sig_mem y)
    rw [lt_sig] at h3
    exact ho.inj (ho.band h3 (hy.trans ev)) hu hy
  · rw [ev]
    refine (hL.past hv ho hu).trans ?_
    rw [N1_2.ofFun_congr fun u hu => (estp_deck S n hu).symm]

end IGBlueprint.Lib.N53_1Fin
