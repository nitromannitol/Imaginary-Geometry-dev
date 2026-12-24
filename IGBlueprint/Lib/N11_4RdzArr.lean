import IGBlueprint.Lib.N11_4RokRoot
import IGBlueprint.Lib.N11_4RmtCar
import IGBlueprint.Lib.N11_4ArbEnd
import IGBlueprint.Lib.N11_4ArvEnd
import IGBlueprint.Lib.N11_4RrdRoot
import IGBlueprint.Lib.N11_4RnrTop

/-! # Node 11.4: the arrival of the redrawn chord from its last open part

`arrPartS_last`: `ArrPartS` from `GoodStepS` alone. The proof is that of `N11_4RokRoot.arrPartS_of_stepsS`, with `matchStepT` (`MatchStep` for tidy chords) for `MatchStep`:
the placed chords of the assembly are tidy (`tidy_of_placed`). All else is put in. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdz
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N11_4Rok IGBlueprint.Lib.N11_4Rmt

/-- **`ArrPartS` from `GoodStepS`.** -/
theorem arrPartS_last {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h4 : GoodStepS k p) : N11_4Rdl.ArrPartS N11_4Gek.AdmUsedK k p := by
  have hr : ∀ s, -2 < wt k p s := fun s => by
    cases s
    exacts [Crl.redrawWeight_gt hk hp .left, Crl.redrawWeight_gt hk hp .right]
  filter_upwards [okStepS hk hp, halfStepA k p, h4, carryStepA p, recPart (Adm := N11_4Gek.AdmUsedK) (fun h => h.used.1.redraw) p, eventually_ge_atTop (64:ℝ)]
    with L h3 h7 h4 h5 h6 hL A hA J₀ J₁ hB
  obtain ⟨d3, h3⟩ := h3 A hA J₀ J₁ hB
  obtain ⟨d7, h7⟩ := h7 A hA J₀ J₁ hB
  obtain ⟨d4, h4⟩ := h4 A hA J₀ J₁ hB
  obtain ⟨d5, Rc, hRc, h5⟩ := h5 A hA J₀ J₁ hB
  obtain ⟨d6, h6⟩ := h6 A hA
  obtain ⟨N, B, δ, H, M₀, q, alt, place, W⟩ := arriveH (fun J hJ hκ => N11_4Arb.arrivalLocalH J hJ .redraw hκ) N11_4Arv.arrivalAt_free Rrd.roomStmt hk hp hL hA hB
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  have hT := W.valid.2.2.1
  obtain ⟨e, fe, e1, e2⟩ := complete_kernel hk hT
  -- the depths
  choose R hR0 hR using fun j : ℕ => N11_4Rnr.nearStep k δ B H hk W.posδ W.posB W.posH N (wt k p) hr _ W.valid (1/((j:ℝ)+1)) (by positivity)
  choose R' hR'0 hR' using fun j : ℕ => matchStepT J₁ hB.ends.ok₁ hB.used₁ (wt k p) hr 1 (wB k p) N B δ H W.posB W.posδ W.posH (R j) (hR0 j)
  let ρ : ℕ → ℝ := fun j => R' j + Rc
  let M := max M₀ (1/q)
  have hM : 0 < M := W.posM.trans_le (le_max_left _ _)
  have hq : 1/M ≤ q := by
    rw [one_div]
    exact inv_le_of_inv_le₀ W.posq (by rw [← one_div]; exact le_max_right _ _)
  let Dm := max (max (max d3 d7) d4) (max (max d5 d6) (40*L+1))
  have key : ∀ (C : Copy A) (D : ℝ), ∃ Q : ArrData, ∀ D₀ D₁, Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → Found Q C p k L D J₀ J₁ D₀ D₁ M ρ := by
    intro C D
    by_cases ht : Dm ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    swap
    · exact ⟨⟨0, 0, univ, inferInstance, measurable_const, MeasurableSet.univ⟩, fun D₀ D₁ hD h => (ht ⟨hD, D₀, D₁, h⟩).elim⟩
    obtain ⟨hD, D₀, D₁, ht⟩ := ht
    obtain ⟨⟨⟨c3, c8⟩, c4⟩, ⟨c5, c6⟩, c7⟩ : ((d3 ≤ D ∧ d7 ≤ D) ∧ d4 ≤ D) ∧ (d5 ≤ D ∧ d6 ≤ D) ∧ 40*L+1 ≤ D := by
      simpa only [Dm, max_le_iff] using hD
    obtain ⟨κ, G, fκ, aG, full, hG⟩ := h4 C D D₀ D₁ c4 ht
    have hval : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
    have hD0 : 0 ≤ D := by linarith
    obtain ⟨Q, hQ⟩ := found_ofA (k := k) (M := M) (q := q) hv aG (h6 C ht.compat D c6 ht.clear) full e1 W.meas W.posM (le_max_left _ _) hq
      (fun w hw m => keyB_rec (by linarith) hval C (by linarith) J₁ D₁ hw m) (fun w hw u m hm => by
        obtain ⟨d, y, P, hκ⟩ := hG w u m hm hw
        have F := h3 C D D₀ D₁ c3 ht w u m d y P
        have H := h7 C D D₀ D₁ c8 ht w u m d y P.placed
        obtain ⟨X, x1, x2, x3, x4, x5, x6, x7⟩ := W.comp _ F.ok H
        rw [key_ofA F] at x3
        rw [← x3, e2 _ x4, hκ]
        rw [x2] at x6
        exact ⟨x7, x6⟩) (ρ := ρ) (fun j hc w hw w' hw' u m m' hm hm' hb hmt => by
        obtain ⟨d, y, P, hκ⟩ := hG w u m hm hw
        obtain ⟨d', y', P', hκ'⟩ := hG w' u m' hm' hw'
        have F := h3 C D D₀ D₁ c3 ht w u m d y P
        have F' := h3 C D D₀ D₁ c3 ht w' u m' d' y' P'
        have H := h7 C D D₀ D₁ c8 ht w u m d y P.placed
        have H' := h7 C D D₀ D₁ c8 ht w' u m' d' y' P'.placed
        obtain ⟨y1, y2, y3⟩ := h5 C D D₀ D₁ c5 ht (R' j) (hR'0 j).le hc w w' u m m' d d' y y' P.placed P'.placed hb hmt
        obtain ⟨X, x1, x2, x3, x4, x5, -⟩ := W.comp _ F.ok H
        obtain ⟨X', x1', x2', x3', x4', x5', -⟩ := W.comp _ F'.ok H'
        rw [key_ofA F] at x3 x5
        rw [key_ofA F'] at x3' x5'
        have ea : X.alt.d = X'.alt.d := by rw [x3, x3', y3]
        have eb : ∀ i, EqOn (X.before.place i) (X'.before.place i) withRails := fun i => (x5 i).trans (by rw [y3]; exact (x5' i).symm)
        have n1 := hR' j _ _ F.ok F'.ok F.whole F'.whole (tidy_of_placed hB ht hD0 P.placed H) (tidy_of_placed hB ht hD0 P'.placed H') rfl y1 y2 X X' x1 x1' x2 x2' ea eb
        have n2 := hR j X X' x1 x1' ea eb n1
        rw [x2, x2'] at n2
        rw [hκ, hκ']
        exact ⟨y3, n2⟩)
    refine ⟨Q, fun D₀' D₁' _ ht' => ?_⟩
    obtain rfl : D₀ = D₀' := ht.unique ht'
    obtain rfl : D₁ = D₁' := by
      have : h₁ J₁ D₁ = h₁ J₁ D₁' := ht.hgt₁.symm.trans ht'.hgt₁
      unfold h₁ at this
      linarith
    exact hQ
  choose Q hQ using key
  refine ⟨M, Dm, Q, hM, fun C D D₀ D₁ hD ht => (hQ C D D₀ D₁ hD ht).holds, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (ρ j)] with R₁ hR₁ C D D₀ D₁ hD ht hc
  exact arrNear_anti hR₁ (by linarith) ((hQ C D D₀ D₁ hD ht).near j (clear_anti (by linarith) hc))

end IGBlueprint.Lib.N11_4Rdz
