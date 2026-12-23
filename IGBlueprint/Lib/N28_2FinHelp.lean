import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinRuleB

/-!
# Node 28.2: an ordinary helper through a physical return

`Fine.stay`: a ray which follows an arc inside its window stays alive at the end of the arc.
`helper_through`: one short helper (`Recruits`) which persists at every visit (`per`) follows the
receiver through every live time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N25_6Fin

/-- During `N`, some ray of the list starts near `a r`, avoids the arc of the receiver up to its first contact
and merges there. -/
def Recruits (a : Passage) (c : ℕ → Passage) (k : ℝ) (N : Set ℝ) : Prop :=
  ∀ r T, a.freshInterval r T → Icc r T ⊆ N → ∀ W ∈ 𝓝 (a.pos r),
    ∃ i, ∃ s ∈ Ioo r T, ∃ t ∈ (c i).I, (c i).fresh t ∧ (c i).earlier t ⊆ W ∧
      (c i).earlier t ∩ a.pos '' Icc r T ⊆ {a.pos s} ∧ a.matchedOut (c i) k s t

variable {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ k : ℝ} {j : ℤ}

theorem points_around' (U : Window) (z : ℂ) {w : ℂ} : w ∈ points (around U z) ↔ w + z ∈ points U := by
  by_cases hU : U = ⊤
  · rw [N25_1Fin.around_top hU, hU]; exact ⟨fun _ => trivial, fun _ => trivial⟩
  · rw [N25_6Fin.points_around hU]; exact Iff.rfl

theorem Fine.stay (h : Fine (around U z) γ) {a : Passage} {s y : ℝ} {σ : ℝ → ℝ} (hsy : s < y)
    (ht : ∀ r ∈ Ico s y, Track a (Passage.fromRay U z γ p θ j) k s r σ)
    (hσ : σ s ∈ (Passage.fromRay U z γ p θ j).I) (hc : ContinuousOn a.pos (Icc s y))
    (hU : a.pos '' Icc s y ⊆ points U) :
    BddAbove (σ '' Ico s y) ∧ sSup (σ '' Ico s y) ∈ (Passage.fromRay U z γ p θ j).I := by
  set c := Passage.fromRay U z γ p θ j with hcd
  set V := around U z with hV
  have hs : s ∈ Ico s y := ⟨le_rfl, hsy⟩
  by_contra hcon
  have key : ∀ n, ∃ r ∈ Ico s y, Ray.endTime V γ n < σ r := by
    by_contra! h1
    obtain ⟨n, h2⟩ := h1
    have h3 : ∀ x ∈ σ '' Ico s y, x ≤ Ray.endTime V γ n := by
      rintro _ ⟨r, hr, rfl⟩; exact h2 r hr
    exact hcon ⟨⟨_, h3⟩, n, csSup_le ⟨_, mem_image_of_mem _ hs⟩ h3⟩
  have hK : IsCompact ((fun w => w - z) '' (a.pos '' Icc s y)) :=
    (isCompact_Icc.image_of_continuousOn hc).image (by fun_prop)
  have hKV : (fun w => w - z) '' (a.pos '' Icc s y) ⊆ ⋃ n, points (exhauster V n) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : w - z ∈ points V := (points_around' U z).2 (by simpa using hU hw)
    obtain ⟨n, hn⟩ : ∃ n, w - z ∈ points (exhauster V n) := by
      by_contra! h2
      rw [← h.cover] at h1
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact h2 i hi
    exact mem_iUnion.2 ⟨n, hn⟩
  have hmono : Monotone fun n => points (exhauster V n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (h.walks.nestedCl n)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => (exhauster V n).isOpen) hKV
    (directed_of_isDirected_le hmono)
  obtain ⟨m, hm⟩ := hσ
  set N := max n m with hN
  have hmN : Ray.endTime V γ m ≤ Ray.endTime V γ N := (h.walks.past (le_max_right n m)).1
  obtain ⟨r, hr, hr'⟩ := key N
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hr.1 (ht r hr).cont
    (⟨hm.trans hmN, hr'.le⟩ : Ray.endTime V γ N ∈ Icc (σ s) (σ r))
  have h1 : c.pos (σ q) = a.pos q := (ht r hr).pos q hq
  rw [hqe, hcd, h.pos_eq (endTime_alive N), (h.walks.read le_rfl).2] at h1
  have h2 : (γ N).η (Ray.endTime V γ N) ∈ points (exhauster V N) := by
    refine hmono (le_max_left n m) (hn ⟨a.pos q, ⟨q, ⟨hq.1, hq.2.trans hr.2.le⟩, rfl⟩, ?_⟩)
    show a.pos q - z = _
    rw [← h1]; ring
  exact (h.walks.cons N).1.1 h2

/-- **One helper runs through every live visit.** -/
theorem helper_through {a : Passage} {c : ℕ → Passage} (pa : IsPath a) (pc : ∀ i, IsPath (c i))
    {O : Set ℂ} (hO : IsOpen O) {s : ℝ} {N : Set ℝ} (hN : N ∈ 𝓝 s) (rec : Recruits a c k N)
    (hs : s ∈ a.I) (hsO : a.pos s ∈ O)
    (dense : ∀ s₀ < s, ∃ r u, s₀ < r ∧ r < u ∧ u < s ∧ a.freshInterval r u)
    (stay : ∀ i x y σ, x < y → (∀ r ∈ Ico x y, Track a (c i) k x r σ) → σ x ∈ (c i).I →
      ContinuousOn a.pos (Icc x y) → a.pos '' Icc x y ⊆ O →
        BddAbove (σ '' Ico x y) ∧ sSup (σ '' Ico x y) ∈ (c i).I)
    (per : ∀ᶠ y in 𝓝 s, ∀ i t, (c i).fresh t → a.matchedIn (c i) k y t → a.matchedOut (c i) k y t) :
    ∃ i, ∃ r t, ∃ τ : ℝ → ℝ, r < s ∧ s < t ∧ Icc r t ⊆ a.I ∧ Track a (c i) k r t τ ∧
      (c i).freshInterval (τ r) (τ t) ∧ (c i).earlier (τ t) ⊆ O := by
  obtain ⟨d₀, hd₀, hsm⟩ := localArc_small (pa.arc s hs)
  obtain ⟨d₁, hd₁, hev⟩ := Metric.eventually_nhds_iff.1
    ((per.and ((localArc_cont (pa.arc s hs)).eventually (hO.mem_nhds hsO))).and hN)
  set d := min d₀ (d₁ / 2) with hd
  have hdpos : 0 < d := lt_min hd₀ (by linarith)
  obtain ⟨hI, hc, hi, -⟩ := hsm d hdpos (min_le_left _ _)
  have hball : ∀ y ∈ Icc (s - d) (s + d), ((∀ i t, (c i).fresh t → a.matchedIn (c i) k y t →
      a.matchedOut (c i) k y t) ∧ a.pos y ∈ O) ∧ y ∈ N := fun y hy => hev (by
    rw [Real.dist_eq, abs_lt]
    have := min_le_right d₀ (d₁ / 2)
    constructor <;> linarith [hy.1, hy.2])
  obtain ⟨r, u, h1, h2, h3, hf⟩ := dense (s - d) (by linarith)
  have hru : Icc r u ⊆ Icc (s - d) (s + d) := Icc_subset_Icc h1.le (by linarith)
  have hus : Icc u (s + d) ⊆ Icc (s - d) (s + d) := Icc_subset_Icc (by linarith) le_rfl
  have hrI : r ∈ Icc (s - d) (s + d) := hru ⟨le_rfl, h2.le⟩
  have hsdI : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  -- a neighborhood which avoids the later arc
  have hcl : IsClosed (a.pos '' Icc u (s + d)) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono hus)).isClosed
  have hW : O ∩ (a.pos '' Icc u (s + d))ᶜ ∈ 𝓝 (a.pos r) := by
    refine inter_mem (hO.mem_nhds (hball r hrI).1.2) (hcl.isOpen_compl.mem_nhds ?_)
    rintro ⟨y, hy, he⟩
    have := hi (hus hy) hrI he
    linarith [hy.1]
  obtain ⟨i, x, hx, t, ht, hft, hW1, hW2, hout⟩ := rec r u hf
    (fun y hy => (hball y (hru hy)).2) _ hW
  have hxI : x ∈ Icc (s - d) (s + d) := hru ⟨hx.1.le, hx.2.le⟩
  obtain ⟨m, hm, σ, rfl, hσ⟩ := (matchedOut_iff pa (pc i) (hI hxI) ht).1 hout
  have hσc : IsPath (c i) := pc i
  have hxsd : x < s + d := by linarith [hx.2]
  have hxS : Icc x (s + d) ⊆ Icc (s - d) (s + d) := Icc_subset_Icc hxI.1 le_rfl
  have ia : InjOn a.pos (Icc x (s + d)) := hi.mono hxS
  -- shorten the first track so that its end is alive
  obtain ⟨dc, hdc, hcI, -⟩ := (pc i).arc _ ht
  obtain ⟨m', hm', -, hm2⟩ := (show Fol a.pos (c i).pos x m σ from ⟨hσ.cont, hσ.mono, hσ.pos⟩).short
    hm hdc
  set q := min m' (s + d) with hq
  have hxq : x < q := lt_min hm'.1 hxsd
  have hσq : Track a (c i) k x q σ := hσ.mono' le_rfl ((min_le_left _ _).trans hm'.2)
  have hqI : σ q ∈ (c i).I := by
    refine hcI ⟨by linarith [hσq.lt hxq], le_trans ?_ hm2⟩
    exact (hσ.mono' le_rfl hm'.2).mono.monotoneOn ⟨hxq.le, min_le_left _ _⟩ ⟨hm'.1.le, le_rfl⟩
      (min_le_left _ _)
  -- every followed visit is fresh for the helper
  have fr : ∀ y ∈ Ioc x (s + d), ∀ τ : ℝ → ℝ, τ x = σ x → Track a (c i) k x y τ → τ y ∈ (c i).I →
      (c i).fresh (τ y) := by
    intro y hy τ hτ hty hyI
    have hlt : σ x < τ y := hτ ▸ hty.lt hy.1
    refine fresh_of hσc hlt ht hyI ?_ ?_
    · rw [← hτ]; exact hty.injOn hy.1.le (ia.mono (Icc_subset_Icc le_rfl hy.2))
    · rw [hty.pos y ⟨hy.1.le, le_rfl⟩]
      intro he
      rcases le_total y u with hyu | hyu
      · have h4 := hW2 ⟨he, ⟨y, ⟨hx.1.le.trans hy.1.le, hyu⟩, rfl⟩⟩
        have h5 := ia ⟨hy.1.le, hy.2⟩ ⟨le_rfl, hxsd.le⟩ h4
        linarith [hy.1]
      · exact (hW1 he).2 ⟨y, ⟨hyu, hy.2⟩, rfl⟩
  obtain ⟨τ, hτ, hτσ, hτI⟩ := propagate hxq (min_le_right _ _) pa (hI hxI) (hI hsdI) ia hσc hσq hqI
    (fun y hy τ h0 h4 => stay i x y τ (hxq.trans hy.1) h4 (h0 ▸ ht)
      (hc.mono ((Icc_subset_Icc le_rfl hy.2).trans hxS))
      (by rintro _ ⟨w, hw, rfl⟩; exact (hball w (hxS ⟨hw.1, hw.2.trans hy.2⟩)).1.2))
    (fun y hy τ h0 h4 h5 => by
      have hyx : x < y := hxq.trans_le hy.1
      have hyI : y ∈ Icc x (s + d) := ⟨hyx.le, hy.2.le⟩
      refine (hball y (hxS hyI)).1.1 i _ (fr y ⟨hyx, hy.2.le⟩ τ h0 h4 h5) ?_
      exact (matchedIn_iff pa hσc (hI (hxS hyI)) h5).2 ⟨x, hyx, τ, rfl, h4⟩)
  have hτx : τ x = σ x := hτσ ⟨le_rfl, hxq.le⟩
  have hTI : ∀ y ∈ Icc x (s + d), τ y ∈ (c i).I := fun y hy =>
    hσc.ord.out (hτx ▸ ht) hτI (hτ.maps hy)
  have hfr : ∀ y ∈ Ioc x (s + d), (c i).fresh (τ y) := fun y hy =>
    fr y hy τ hτx (hτ.mono' le_rfl hy.2) (hTI y ⟨hy.1.le, hy.2⟩)
  set r' := (u + s) / 2 with hr'
  have hr1 : u < r' := by linarith
  have hr2 : r' < s := by linarith
  have hxr : x < r' := hx.2.trans hr1
  have hsub : Icc r' (s + d) ⊆ Icc x (s + d) := Icc_subset_Icc hxr.le le_rfl
  have hr'I : r' ∈ Icc x (s + d) := ⟨hxr.le, by linarith⟩
  have heI : s + d ∈ Icc x (s + d) := ⟨hxsd.le, le_rfl⟩
  have hT := hτ.mono' hxr.le le_rfl
  refine ⟨i, r', s + d, τ, hr2, by linarith, hsub.trans (hxS.trans hI), hT,
    ⟨hT.lt (by linarith), hσc.ord.out (hTI _ hr'I) hτI, fun w hw => ?_⟩, ?_⟩
  · rw [← hT.image (by linarith)] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact hfr y ⟨hxr.trans_le hy.1, hy.2⟩
  · have h4 : (c i).pos '' ((c i).I ∩ Iic (τ (s + d))) ⊆
        (c i).earlier (σ x) ∪ a.pos '' Icc x (s + d) := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      rcases le_total w (σ x) with hw | hw
      · exact Or.inl (subset_closure ⟨w, ⟨hw1, hw⟩, rfl⟩)
      · have : w ∈ τ '' Icc x (s + d) := by
          rw [hτ.image hxsd.le, hτx]; exact ⟨hw, hw2⟩
        obtain ⟨y, hy, rfl⟩ := this
        exact Or.inr ⟨y, hy, (hτ.pos y hy).symm⟩
    refine (closure_minimal h4 (isClosed_earlier.union
      (isCompact_Icc.image_of_continuousOn (hc.mono hxS)).isClosed)).trans (union_subset ?_ ?_)
    · exact fun w hw => (hW1 hw).1
    · rintro _ ⟨y, hy, rfl⟩; exact (hball y (hxS hy)).1.2

end IGBlueprint.Lib.N28_2Fin
