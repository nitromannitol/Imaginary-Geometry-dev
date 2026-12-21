import IGBlueprint.Lib.N28_2SameInTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Directional weighted agreement transfers through two local clocks
on closed subintervals inside their open domains. The proof pulls
back the full two-secant neighborhood test in `Passage.agreesOn`. -/
theorem agreesOn_of_clock_maps {k : ℝ} {a b A B : Passage} {s t u v r w x y : ℝ}
    {s₀ t₀ u₀ v₀ : ℝ}
    (M : LocalClockMatch k A a s₀ u₀) (N : LocalClockMatch k B b t₀ v₀)
    (hM : ∀ z ∈ Icc r w, M.J ∈ 𝓝 z) (hN : ∀ z ∈ Icc x y, N.J ∈ 𝓝 z)
    (hMr : MapsTo M.R (Icc r w) (Icc s t)) (hNr : MapsTo N.R (Icc x y) (Icc u v))
    (heq : A.piece r w = B.piece x y) (hag : a.agreesOn b k s t u v) :
    A.agreesOn B k r w x y := by
  refine ⟨heq,?_⟩
  intro z hz q hq hpq
  have hzJ := mem_of_mem_nhds (hM z hz)
  have hqJ := mem_of_mem_nhds (hN q hq)
  have hphys : a.pos (M.R z) = b.pos (N.R q) :=
    (M.pos z hzJ).trans (hpq.trans (N.pos q hqJ).symm)
  have hev := hag.2 (M.R z) (hMr hz) (N.R q) (hNr hq) hphys
  have hMc : ContinuousAt M.R z := (M.cont z hzJ).continuousAt (hM z hz)
  have hNc : ContinuousAt N.R q := (N.cont q hqJ).continuousAt (hN q hq)
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (M.R p.1,N.R p.2)
  have hFc : ContinuousAt F (z,q) := (hMc.comp continuous_fst.continuousAt).prodMk
    (hNc.comp continuous_snd.continuousAt)
  have hFF : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (F p.1,F p.2)) ((z,q),(z,q)) :=
    (hFc.comp continuous_fst.continuousAt).prodMk (hFc.comp continuous_snd.continuousAt)
  filter_upwards [hFF.eventually hev] with P htest
  intro h1 h2 h3 h4 hlt1 hlt2 hp hp'
  have h1J := mem_of_mem_nhds (hM P.1.1 h1)
  have h2J := mem_of_mem_nhds (hN P.1.2 h2)
  have h3J := mem_of_mem_nhds (hM P.2.1 h3)
  have h4J := mem_of_mem_nhds (hN P.2.2 h4)
  have he1 := (M.pos P.1.1 h1J).trans (hp.trans (N.pos P.1.2 h2J).symm)
  have he2 := (M.pos P.2.1 h3J).trans (hp'.trans (N.pos P.2.2 h4J).symm)
  have h := htest (hMr h1) (hNr h2) (hMr h3) (hNr h4)
    (M.mono h1J h3J hlt1) (N.mono h2J h4J hlt2) he1 he2
  exact (M.secant P.1.1 h1J P.2.1 h3J hlt1).trans
    (h.trans (N.secant P.1.2 h2J P.2.2 h4J hlt2).symm)

end IGBlueprint.Lib.N28_2
