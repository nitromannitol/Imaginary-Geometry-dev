import IGBlueprint.Lib.N27_5FinHRRead
import IGBlueprint.Lib.N27_5FinHRBack

/-!
# Node 27.5, the heights read from the field: the exit of a passage is a cut of the stopped ray

`cut_eq`: the exit time of a passage from a rational disc is the cut of the ray stopped at the exit from a larger
window. `tipVal_of_exit`: so the tip statement at the cut gives the tip statement of the ray. `exists_level_exit`:
one of countably many windows contains the past and the disc at the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb)
open IGBlueprint.Lib.N27_5Fin (chartMap tmG)
open IGBlueprint.Lib.N25_1Fin (mem_around Rg.stop_absolute Rg.level Rg.level_absolute Rg.adm_stop Wins)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

/-- The statement at a tip reads the past only. -/
theorem TipVal.past {W : Window} {p : Seed} {e e' : PlaneRay} {f : Fld W} {τ ρ : ℝ} {c w : ℂ}
    (he : e.absolute τ = e'.absolute τ) (H : TipVal p e f τ c ρ w) : TipVal p e' f τ c ρ w := by
  have h1 : e.trace τ = e'.trace τ := by
    rw [(N22_1Fin.SamePast.absolute e τ).trace le_rfl, he, ← (N22_1Fin.SamePast.absolute e' τ).trace le_rfl]
  have h2 : e.U τ = e'.U τ := by
    have := congrFun (congrArg PlaneRay.U he) τ
    simpa [PlaneRay.absolute] using this
  have h3 : e.η τ = e'.η τ := by
    have := congrFun (congrArg PlaneRay.η he) τ
    simpa [PlaneRay.absolute] using this
  unfold TipVal chartMap at H ⊢
  rw [h1, h2, h3] at H
  exact H

variable {U V : Window} {z : ℂ} {g : Ray} {p : Seed} {θ T : ℝ} {m : ℤ} {n : ℕ} {r : ℚ} {b c : ℚ × ℚ × ℚ}
  {w : ℚ × ℚ} {O : Window}

/-- **The tip statement at the exit of a passage.** -/
theorem tipVal_of_exit (hF : Fine (around U z) g) (hg : N25_1Fin.Rg p (around U z) g) (h0 : (0 : ℂ) ∈ points V)
    (hW : insideCompactly V (around U z)) (hT : T ≤ Ray.endTime (around U z) g n)
    (hTV : T < (Ray.stop (around U z) V g).exitTime V) (hE : Exit (Passage.fromRay U z g p θ m) O z T r b c w)
    {W : Window} {f : Fld W}
    (hR : TipRel p V z r b (rc c - z) (c.2.2 : ℝ) (rp w - z) f (Ray.stop (around U z) V g)) :
    TipVal p (g n) f T (rc c - z) (c.2.2 : ℝ) (rp w - z) := by
  set a := Passage.fromRay U z g p θ m with ha
  set e := Ray.stop (around U z) V g with he
  obtain ⟨n', hn1, hn2, -, -⟩ := hg.level h0 hW n
  have hab : e.absolute T = (g n).absolute T :=
    (Rg.stop_absolute h0 hW hg hTV.le hn2).trans (hg.level_absolute hn1 hT).symm
  have hη : ∀ t ≤ T, e.η t = (g n).η t := fun t ht => by
    have := congrFun (congrArg PlaneRay.η hab) t
    simpa [PlaneRay.absolute, min_eq_right ht] using this
  have hpos : ∀ t ≤ T, a.pos t = e.η t + z := fun t ht => by rw [hη t ht]; exact ray_pos hF hT ht
  have htr : e.trace T = (g n).trace T := by
    rw [(N22_1Fin.SamePast.absolute e T).trace le_rfl, hab, ← (N22_1Fin.SamePast.absolute (g n) T).trace le_rfl]
  have hadm := hg.adm_stop h0 hW
  have hTI : T ∈ a.I := localArc_mem hE.fresh.1
  have hcut : cutG V z b r e = T := by
    have h1 : IsLeast (offS V z b r e) T := by
      refine ⟨⟨hE.lt.le, Or.inl ?_⟩, fun t ht => ?_⟩
      · show e.η T + z ∉ rb b
        rw [← hpos T le_rfl]; exact hE.leave
      · by_contra hlt
        rw [not_le] at hlt
        rcases ht.2 with h2 | h2
        · refine h2 ?_
          show e.η t + z ∈ rb b
          rw [← hpos t hlt.le]; exact hE.stay t ⟨ht.1, hlt⟩
        · exact h2 (hadm.leaves.2 t (hlt.trans hTV))
    unfold cutG
    rw [h1.csInf_eq, min_eq_left hTV.le]
  unfold TipRel at hR
  rw [hcut] at hR
  refine (hR (fun u hu => ?_) ?_ fun s hs => ?_).past hab
  · intro h
    refine fresh_ne hE.fresh (low_alive hTI hu.le) hu ?_
    rw [hpos u hu.le, hpos T le_rfl, h]
  · exact mem_rb.1 (by rw [← hpos T le_rfl]; exact hE.mem)
  · have hbl : ∀ᶠ t in 𝓝[>] T, a.pos t ∈ ball (a.pos T) s :=
      mem_nhdsWithin_of_mem_nhds ((localArc_cont hE.fresh.1).eventually_mem (ball_mem_nhds _ hs))
    obtain ⟨t, t1, t2, t3⟩ := (hE.next.and_eventually (hbl.and (fresh_after hE.fresh))).exists
    have hw : rp w ∈ rb c \ a.earlier T := connectedComponentIn_nonempty_iff.1 ⟨_, t1⟩
    rw [rg_eq hF hT hE.start hw] at t1
    obtain ⟨x, hx, hxe⟩ := t1
    beta_reduce at hxe
    have hxt : a.pos t - z = x := by rw [← hxe, add_sub_cancel_right]
    refine ⟨x, ⟨?_, fun h => t3 ?_⟩, by rw [htr]; exact hx⟩
    · have t2' : a.pos t ∈ ball (a.pos T) s := t2
      rw [hpos T le_rfl, mem_ball_iff_norm] at t2'
      rw [mem_ball_iff_norm, ← hxt]
      have : a.pos t - z - e.η T = a.pos t - (e.η T + z) := by ring
      rw [this]; exact t2'
    · rw [htr, ← hxt] at h
      exact (mem_past hF hT ray_ne).1 h

/-- **A window for the exit.** -/
theorem exists_level_exit (hF : Fine (around U z) g) (hg : N25_1Fin.Rg p (around U z) g) {W : ℕ → Window}
    (hW : Wins U z W) (hO : O ≤ U) (hT : T ≤ Ray.endTime (around U z) g n)
    (hE : Exit (Passage.fromRay U z g p θ m) O z T r b c w) : ∃ k, closure (ball (rc c - z) (c.2.2 : ℝ)) ⊆ points (W k) ∧
      T < (Ray.stop (around U z) (W k) g).exitTime (W k) := by
  have hin : ∀ k, insideCompactly (W k) (around U z) := fun k =>
    ⟨hW.cpt k, fun w hw => mem_around.2 (hW.sub k w hw)⟩
  have hz : z ∈ points U := by
    have := hW.sub 0 0 (subset_closure (hW.zero 0)); rwa [zero_add] at this
  have hadm := hg.adm n
  have hmem : (g n).η T ∈ ball (rc c - z) (c.2.2 : ℝ) := mem_rb.1 (by
    rw [← ray_pos (p := p) (θ := θ) (m := m) hF hT le_rfl]; exact hE.mem)
  have hρ : (0 : ℝ) < c.2.2 := pos_of_mem_ball hmem
  have hKc : IsConnected (closure (ball (rc c - z) (c.2.2 : ℝ))) :=
    ((convex_ball _ _).isConnected ⟨_, hmem⟩).closure
  have hK : IsConnected (closure (ball (rc c - z) (c.2.2 : ℝ)) ∪ (g n).trace T) :=
    hKc.union ⟨(g n).η T, subset_closure hmem, mem_insert_of_mem _ ⟨T, mem_Iic.2 le_rfl, rfl⟩⟩
      (N22_1Fin.trace_isConnected hadm.tendsto hadm.continuous_η.continuousOn)
  obtain ⟨k, hk⟩ := hW.cover _ (isBounded_ball.isCompact_closure.union
    (N25_1Fin.isCompact_trace' hadm.continuous_η hadm.tendsto T)) hK (Or.inr (mem_insert _ _)) (by
      rintro x (hx | hx)
      · have h1 : closure (ball (rc c - z) (c.2.2 : ℝ)) = Homeomorph.addRight z ⁻¹' closure (rb c) := by
          rw [Homeomorph.preimage_closure]
          congr 1
          ext y; exact mem_rb.symm
        rw [h1] at hx
        exact hO (hE.sub hx)
      · rcases hx with rfl | ⟨t, ht, rfl⟩
        · rwa [zero_add]
        · exact mem_around.1 (hF.walks.inside n t (le_trans ht hT)))
  exact ⟨k, subset_union_left.trans hk, hg.lt_of_trace_sub (hW.zero k) (hin k) hT (subset_union_right.trans hk)⟩

end IGBlueprint.Lib.N27_5FinHR
