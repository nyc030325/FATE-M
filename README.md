好的，没问题。这是根据您提供的论文内容和参考样式，生成的精美 Markdown 格式的 README 文件。

---

# BFS-Prover-V2: Scaling Automated Theorem Proving with Dual Training and Inference Innovations

**[Website]** **[Hugging Face]** **[arXiv]** **[License]**

## 1. Introduction

We introduce `BFS-Prover-V2`, a system designed to address the dual scaling problem in automated theorem proving: scaling up both training-time reinforcement learning (RL) and inference-time compute. Our approach incorporates two primary innovations:

1.  **A Novel Multi-Turn Off-Policy RL Framework:** Inspired by AlphaZero, we use a multi-stage expert iteration pipeline to continually improve our LLM step-prover. To overcome the performance plateaus that typically limit long-term RL, this framework features adaptive tactic-level data filtering to create an automated curriculum and periodic full-model retraining to escape local optima and sustain learning.

2.  **A Planner-Enhanced Multi-Agent Search Architecture:** To scale reasoning at inference time, we employ a hierarchical architecture. A general reasoning model acts as a high-level **planner**, decomposing complex theorems into simpler subgoals. This dramatically reduces the search space, allowing a team of parallel **prover** agents to efficiently collaborate by leveraging a shared proof cache.

Our system achieves new state-of-the-art results on established formal mathematics benchmarks, scoring **95.08% on the MiniF2F** test set and **41.4% on the ProofNet** test set. This performance largely outperforms previous LLM step-provers and is competitive with the strongest whole-proof generation models.

## 2. Benchmark Performance

`BFS-Prover-V2`'s dual approach to scaling allows it to achieve top-tier performance with high efficiency.

| Model                         | MiniF2F (test) | ProofNet (test) | Approach                      |
| :---------------------------- | :------------- | :-------------- | :---------------------------- |
| **BFS-Prover-V2 (This Work)** | **95.08%**     | **41.4%**       | **Step-Prover (RL + Planner)**  |
| Goedel-Prover-V2-32B          | 90.4%          | -               | Whole-Proof Generation        |
| Kimina-Prover-72B             | 87.8%          | -               | Whole-Proof Generation        |
| DeepSeek-Prover-V2-671B       | 87.3%          | 35.5%           | Whole-Proof Generation        |
| Intern-Prover-V2.5            | 81.2%          | -               | Step-Prover                   |
| BFS-Prover-V1                 | 79.1%          | 30.2%           | Step-Prover                   |

*Performance numbers for other models are sourced from their respective papers and public leaderboards.*

## 3. The Dual Scaling Approach

### 3.1 Training-Time Scaling: Overcoming Plateaus with Adaptive RL

Our expert iteration pipeline is designed for sustained, long-term improvement. By periodically retraining the model on a refined dataset of its own best proofs, we escape performance plateaus and unlock new capabilities, as shown by the jumps in performance below.

![Sustained Performance Improvement through Expert Iteration and Periodic Retraining](https://raw.githubusercontent.com/user-attachments/assets/e06b7a54-7334-45b6-993d-82d1b0d2d78d)
*Figure 1: Performance on MiniF2F over dozens of expert iteration rounds. Periodic retraining (red squares) allows the model to break out of local optima and continue improving its performance ceiling.*

### 3.2 Inference-Time Scaling: Planner-Enhanced Multi-Agent Search

Our planner-prover architecture mimics a human mathematician's workflow by first outlining a high-level strategy (identifying key lemmas) and then executing the detailed proof steps. The planner generates intermediate `have` statements, which are then proven by the prover agents.

For example, when proving the IMO 2001 Problem 6, the planner might propose the following subgoals, which are then solved by the provers:
```lean
-- Subgoal 1: Proposed by Planner
have h_rearranged: a^2 - a*c + c^2 = b^2 + b*d + d^2 := by
  -- Proof found by Prover Agent 1
  ...

-- Subgoal 2: Proposed by Planner, using the result of Subgoal 1
have h_identity_factored: (a + c) * (a^2 - a*c + c^2) = (b - d) * (b^2 + b*d + d^2) := by
  -- Proof found by Prover Agent 2, using h_rearranged
  ...
```
This decomposition makes intractable problems manageable and enables efficient parallelization across multiple prover agents.

## 4. Model & Dataset Downloads

We release our `BFS-Prover-V2` models to foster future research in automated reasoning and neuro-symbolic AI.

| Model               | Download                                                                  |
| :------------------ | :------------------------------------------------------------------------ |
| BFS-Prover-V2-32B   | 🤗[Download](https://huggingface.co/ByteDance/BFS-Prover-V2-32B)           |
| BFS-Prover-V2-8B    | 🤗[Download](https://huggingface.co/ByteDance/BFS-Prover-V2-8B)            |

## 5. Environment Setup

Our system is built on Lean 4 and its corresponding `mathlib`. Please follow the instructions below to set up the environment.

**Requirements**
*   Supported platform: Linux
*   Python 3.10+
*   Conda

**Installation**

1.  **Install Lean 4**

    Follow the instructions on the [Lean 4 installation page](https://lean-lang.org/toolchains/releases/4.9.0/) to set up Lean 4 (we recommend version `4.9.0`).

2.  **Clone the repository**
    ```bash
    git clone --recurse-submodules https://github.com/ByteDance/BFS-Prover-V2.git
    cd BFS-Prover-V2
    ```

3.  **Install required packages**
    ```bash
    conda env create -f environment.yml
    conda activate bfsprover2
    ```

4.  **Build Mathlib**
    ```bash
    cd mathlib4
    lake build
    cd ..
    ```

5.  **Test the Lean environment**
    ```bash
    python lean_dojo_env/repl_server.py
    ```
    If you see "Lean REPL server started", the environment is set up correctly.

## 6. Quick Start

You can use our model directly with Hugging Face's `transformers` library for tactic generation.

```python
from transformers import AutoModelForCausalLM, AutoTokenizer
import torch

# Set a seed for reproducibility
torch.manual_seed(42)

# Load the model and tokenizer
model_id = "ByteDance/BFS-Prover-V2-32B"
tokenizer = AutoTokenizer.from_pretrained(model_id)
model = AutoModelForCausalLM.from_pretrained(
    model_id, 
    device_map="auto", 
    torch_dtype=torch.bfloat16, 
    trust_remote_code=True
)

# Define the current proof state
proof_state = """
import Mathlib.Tactic

theorem simple_inverse_exercise (x y : ℝ) (h₁ : y = x + 1) (h₂ : x*y = 1) : x*x = -x + 1 := by
  sorry
"""

# Format the prompt for the model
prompt = f"[GOAL]{proof_state.strip()}"
inputs = tokenizer(prompt, return_tensors="pt").to(model.device)

# Generate the next tactic
outputs = model.generate(inputs, max_new_tokens=100, num_return_sequences=1)
generated_tactic = tokenizer.decode(outputs[0], skip_special_tokens=True)

print(generated_tactic)
# Expected output might start with something like:
# [GOAL]
# import Mathlib.Tactic
# 
# theorem simple_inverse_exercise (x y : ℝ) (h₁ : y = x + 1) (h₂ : x*y = 1) : x*x = -x + 1 := by
#  rw [h₁] at h₂;
```

## 7. Batch Inference

For running inference on a benchmark like MiniF2F, please use our provided scripts.

```bash
bash scripts/run_benchmark.sh --model_path ByteDance/BFS-Prover-V2-32B --benchmark minif2f_test
```

## 8. Citation

If you find our work useful, please consider citing our paper.

```bibtex
@article{xin2025bfsproverv2,
  title={{BFS-Prover-V2}: Scaling Automated Theorem Proving with Dual Training and Inference Innovations},
  author={Xin, Ran and Shen, Kai and and others},
  journal={arXiv preprint},
  year={2025}
}
```