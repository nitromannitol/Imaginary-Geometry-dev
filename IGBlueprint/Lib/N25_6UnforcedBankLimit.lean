import IGBlueprint.Lib.N25_6SeparatedBankLimit
import IGBlueprint.Lib.N25_6CoincidentBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- Even at either coincident separator, the unforced bank fixes the
same absolute normalization. At zero use the positive bank and at
the full turn use the negative bank. -/
theorem coincident_unforced_bank_limit {k : ℝ} (hk : flowing k)
    {e : PlaneRay} {s : ℝ}
    {F : ℂ→ℂ} {z : ℂ} {δ θ : ℂ→ℝ} {u b : ℝ}
    (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hG : Tendsto (fun w=>e.jCoord s (F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (cis b)))
    (hδ : Tendsto δ (𝓝[H] (u:ℂ)) (𝓝 b))
    (hθ : Tendsto θ (𝓝[H] (u:ℂ)) (𝓝 (b+π/2)))
    (hside : (e.X s=0∧b+e.U s∈Ioo 0 fullTurn)∨
      (e.X s=fullTurn∧b+e.U s∈Ioo (-fullTurn) 0)) :
    Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-
      chi k*(exteriorPhase e s (F w-z)-2*δ w+θ w))
      (𝓝[H] (u:ℂ)) (𝓝 (if 0<b+e.U s then lam k else -lam k)) := by
  let P:=Seed.flow k 0 0
  have hturn : 0<fullTurn := by unfold fullTurn;positivity
  have hw : cis b≠cis (-(e.U s)) := by
    intro he
    have h1 : b-(-e.U s)<2*π := by rcases hside with ⟨_,h⟩|⟨_,h⟩ <;> unfold fullTurn at * <;> linarith [h.2]
    have h2 : -e.U s-b<2*π := by rcases hside with ⟨_,h⟩|⟨_,h⟩ <;> unfold fullTurn at * <;> linarith [h.1]
    have he':=SectorSeparation.eq_of_cis_eq he h1 h2
    rcases hside with ⟨_,h⟩|⟨_,h⟩ <;> linarith [h.1,h.2]
  have hv : cis b≠cis (-(e.V s)) := by
    unfold PlaneRay.V
    rcases hside with ⟨hX,_⟩|⟨hX,_⟩
    · simpa [hX] using hw
    · rw [hX,show -(e.U s+fullTurn)= -e.U s-fullTurn by ring,
        sub_eq_add_neg,N21_2.cis_add,show cis (-fullTurn)=1 by
          unfold fullTurn;simpa using N21_2.cis_int (-1),mul_one]
      exact hw
  have hcont := harmonic_continuousAt_cis (e.lifted P.ρ s) P.q P.C b hw
    (fun i=>by
      have hi : i=(show (e.lifted P.ρ s).Idx from (0:Fin 1)) := by
        change (show Fin 1 from i)=0
        exact Subsingleton.elim _ _
      subst i;exact hv)
  have hh:=hcont.tendsto.comp hG
  have h := (hh.add (hδ.const_mul (2*chi k))).sub (hθ.const_mul (chi k))
  have hval : (e.lifted P.ρ s).harmonic P.q P.C (cis b)+(2*chi k)*b-chi k*(b+π/2)=
      (if 0<b+e.U s then lam k else -lam k) := by
    rcases hside with ⟨hX,hr⟩|⟨hX,hl⟩
    · have he:=coincident_zero_bank hk (Or.inr hr)
      unfold PlaneRay.lifted PlaneRay.V
      dsimp only at he
      rw [hX,add_zero]; erw [he]; simp only [if_pos hr.1]; try ring
    · have he:=coincident_full_bank hk (Or.inl hl)
      unfold PlaneRay.lifted PlaneRay.V
      dsimp only at he
      rw [hX]; erw [he]; simp only [if_neg (not_lt_of_gt hl.2)]; try ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [flow_corrected_mean k hk.1 e s F δ θ z w (hmap hw)]
  dsimp only [Function.comp_apply]
  try ring

end IGBlueprint.Lib.N25_6
