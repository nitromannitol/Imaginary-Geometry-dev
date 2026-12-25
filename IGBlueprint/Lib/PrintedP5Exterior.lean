import IGBlueprint.Lib.PrintedP5Fresh
import IGBlueprint.Lib.N28_2P4Stage
import IGBlueprint.Lib.N29_6Arms
import IGBlueprint.Lib.N24_3FinMean
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# IG IV, Theorem 1.7: a short fresh ray closes no pocket

A ray is stopped at `T`. From a time `v` on it stays in an open set `B`, and it visits every point of `B` at most once.
Then every point near `η v` off the trace is in the exterior domain at the time `T` (`exterior_near`): both sides of the ray
at `η v` are seen from infinity. `Short.exterior` is this for the short fresh rays along a line.

Proof: a little before `v` the domain contains `η v`. The later piece of the ray is a simple arc which meets the earlier
trace in one point, so it separates nothing (Janiszewski).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- A simple arc does not separate the plane, over any interval. -/
theorem joined_off_arc {γ : ℝ → ℂ} {s T : ℝ} (hsT : s < T) (hc : ContinuousOn γ (Icc s T)) (hi : InjOn γ (Icc s T))
    {a b : ℂ} (ha : a ∉ γ '' Icc s T) (hb : b ∉ γ '' Icc s T) : b ∈ connectedComponentIn (γ '' Icc s T)ᶜ a := by
  have hd : 0 < T - s := sub_pos.2 hsT
  have hm : MapsTo (fun u : ℝ => s + (T - s) * u) (Icc 0 1) (Icc s T) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have he : (fun u : ℝ => γ (s + (T - s) * u)) '' Icc 0 1 = γ '' Icc s T := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, hm hu, rfl⟩
    · rintro _ ⟨m, hm', rfl⟩
      refine ⟨(m - s) / (T - s), ⟨div_nonneg (by linarith [hm'.1]) hd.le, (div_le_one hd).2 (by linarith [hm'.2])⟩, ?_⟩
      show γ (s + (T - s) * ((m - s) / (T - s))) = γ m
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  rw [← he] at ha hb ⊢
  refine N24_5Ray.mem_cc_of_arc (hc.comp (by fun_prop) hm) (fun x hx y hy hxy => ?_) ha hb
  have := hi (hm hx) (hm hy) hxy
  exact mul_left_cancel₀ hd.ne' (add_left_cancel this)

/-- **A fresh ray closes no pocket.** -/
theorem exterior_near {e : PlaneRay} (hg : e.generated) (hc : Continuous e.η) {v T : ℝ} (hv : v < T) {B : Set ℂ}
    (hB : IsOpen B) (h0 : (0 : ℂ) ∉ B) (hin : ∀ m ∈ Icc v T, e.η m ∈ B)
    (once : ∀ m ≤ T, ∀ m' ≤ T, e.η m ∈ B → e.η m' = e.η m → m' = m) :
    ∀ᶠ z in 𝓝 (e.η v), z ∉ e.trace T → pt z ∈ e.domain T := by
  obtain ⟨s, hsv, hs⟩ : ∃ s < v, ∀ m ∈ Icc s T, e.η m ∈ B := by
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (hB.mem_nhds (hin v ⟨le_rfl, hv.le⟩)))
    refine ⟨v - δ / 2, by linarith, fun m hm => ?_⟩
    rcases le_or_gt v m with h | h
    · exact hin m ⟨h, hm.2⟩
    · refine hd ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hm.1]
  have hsT : s < T := hsv.trans hv
  have HK : N24_3Fin.Hull (e.trace s) := N24_3Fin.hull_trace (hg s) le_rfl
  have HT : N24_3Fin.Hull (e.trace T) := N24_3Fin.hull_trace (hg T) le_rfl
  have offK : N24_3Fin.ext (e.trace s) ⊆ (e.trace s)ᶜ := fun x hx h =>
    connectedComponentIn_subset _ _ hx ⟨x, h, rfl⟩
  have offT : N24_3Fin.ext (e.trace T) ⊆ (e.trace T)ᶜ := fun x hx h =>
    connectedComponentIn_subset _ _ hx ⟨x, h, rfl⟩
  have hopen : IsOpen (unboundedComp (e.trace s)) := HK.isClosed_pt.isOpen_compl.connectedComponentIn
  -- the trace is the earlier trace and a simple arc, with one common point
  set A := e.η '' Icc s T with hA
  have hi : InjOn e.η (Icc s T) := fun x hx y hy hxy => once y hy.2 x hx.2 (hs y hy) hxy
  have hun : e.trace T = e.trace s ∪ A := by
    unfold PlaneRay.trace
    rw [insert_union, hA, ← image_union, Iic_union_Icc_eq_Iic hsT.le]
  have hcap : e.trace s ∩ A = {e.η s} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_insert_of_mem _ ⟨s, mem_Iic.2 le_rfl, rfl⟩, ⟨s, ⟨le_rfl, hsT.le⟩, rfl⟩⟩)
    rintro x ⟨hx, m, hm, rfl⟩
    rcases hx with hx | ⟨m', hm', hx⟩
    · exact absurd (hx ▸ hs m hm) h0
    · have h1 : m' = m := once m hm.2 m' (le_trans hm' hsT.le) (hs m hm) hx
      have h2 : m = s := le_antisymm (h1 ▸ hm') hm.1
      rw [h2]
      rfl
  -- the point is in the earlier domain
  have hvB : e.η v ∈ B := hs v ⟨hsv.le, hv.le⟩
  have hvK : e.η v ∉ e.trace s := by
    rintro (h | ⟨m, hm, h⟩)
    · exact h0 (h ▸ hvB)
    · have h1 : m = v := once v hv.le m (le_trans hm hsT.le) hvB h
      exact absurd (h1 ▸ hm : v ≤ s) (not_le.2 hsv)
  have hvD : pt (e.η v) ∈ unboundedComp (e.trace s) := by
    by_contra h
    obtain ⟨y, hy, hye⟩ := N29_6.frontier_unboundedComp_subset HK.comp
      (show pt (e.η v) ∈ frontier (unboundedComp (e.trace s)) from
        ⟨N28_2P4.eta_mem_closure_domain hg hsv.le, by rwa [hopen.interior_eq]⟩)
    exact hvK (OnePoint.coe_injective hye ▸ hy)
  filter_upwards [(hopen.preimage OnePoint.continuous_coe).mem_nhds hvD] with z hz hzT
  -- a point far away which is in both domains
  obtain ⟨y, hyK, hyT⟩ := (HK.ext_cocompact.and HT.ext_cocompact).exists
  have hyT' : y ∉ e.trace s ∪ A := hun ▸ offT hyT
  have hzT' : z ∉ e.trace s ∪ A := hun ▸ hzT
  have c1 : y ∈ connectedComponentIn (e.trace s)ᶜ z := HK.isPreconnected_ext.subset_connectedComponentIn hz offK hyK
  have c2 : y ∈ connectedComponentIn Aᶜ z :=
    joined_off_arc hsT hc.continuousOn hi (fun h => hzT' (Or.inr h)) fun h => hyT' (Or.inr h)
  have key := QuantumZipper.CA.Topo.janiszewski HK.comp (isCompact_Icc.image hc)
    (hcap ▸ isPreconnected_singleton) hzT' hyT' c1 c2
  rw [← hA, ← hun] at key
  have hpre : IsPreconnected (pt '' connectedComponentIn (e.trace T)ᶜ z) :=
    isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn
  have hsub : pt '' connectedComponentIn (e.trace T)ᶜ z ⊆ (pt '' e.trace T)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact connectedComponentIn_subset _ _ hx (OnePoint.coe_injective he ▸ hx')
  have hyD : pt y ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole := hyT
  show pt z ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole
  rw [connectedComponentIn_eq hyD]
  exact hpre.subset_connectedComponentIn ⟨y, key, rfl⟩ hsub ⟨z, mem_connectedComponentIn hzT, rfl⟩

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {f : Fld U}

/-- **Both sides of the line are exterior** for a short fresh ray at its clock. -/
theorem Short.exterior {u : ℝ → ℂ} {t : ℝ} {i : ℕ} {q : ℚ × ℚ} {ρ : ℚ} {n : ℤ} {o : ℚ} {g : PlaneField} {v s r : ℝ}
    {B : Set ℂ} (h : Short hk hG F φ w f u t i q ρ n o g v s r B) :
    ∀ᶠ y in 𝓝 (Complex.exp (u t)), y ∉ (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace →
      pt (y - sk w i) ∈ (ray F φ (sk w i) g).domain o := by
  set e := ray F φ (sk w i) g with he
  set z := sk w i with hz
  have hn := (h.gd.rd i).nice
  have hpos : ∀ m, ln F φ z g m = e.η m + z := fun m => rfl
  have hx : Complex.exp (u t) - z = e.η v := by
    rw [← h.germ.pos, hpos, add_sub_cancel_right]
  have key := exterior_near (e := e) (fun T => (hn.full.can.2 T).1) hn.cont h.clock (B := (fun y => y + z) ⁻¹' B)
    (h.isOpen.preimage (by fun_prop)) (by simpa using h.away) (fun m hm => h.ahead m hm)
    (fun m hm m' hm' hy hq => h.once m hm m' hm' hy (by rw [hpos, hpos, hq]))
  rw [← hx] at key
  have hct : Tendsto (fun y : ℂ => y - z) (𝓝 (Complex.exp (u t))) (𝓝 (Complex.exp (u t) - z)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [hct.eventually key] with y hy hyn
  refine hy fun hyt => hyn ?_
  unfold rayCut
  rw [h.stop, trace_cut h.gd]
  rcases hyt with hy0 | ⟨m, hm, hmy⟩
  · exact Or.inl (sub_eq_zero.1 hy0)
  · exact Or.inr ⟨m, hm, by rw [hpos, show e.η m = y - z from hmy, sub_add_cancel]⟩

end IGBlueprint.PrintedP5
