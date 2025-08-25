Here is the modified README file, updated with the content from the provided paper while preserving the original format.

***

<div align="center">
    <h1> <a href="http://blog.bytedance-seed.com"> <strong>BFS-Prover-V2: Scaling up Multi-Turn Off-Policy RL and Multi-Agent Tree Search for LLM Step-Provers</strong></a></h1>
</div>

<div align="center">
  
[![Website](https://img.shields.io/badge/%F0%9F%A4%96%20Homepage-BFS_Prover-536af5?color=536af5&logoColor=white)](http://blog.bytedance-seed.com)
[![Hugging Face](https://img.shields.io/badge/%F0%9F%A4%97%20Hugging%20face-BFS_Prover-ffc107?color=ffc107&logoColor=white)](https://huggingface.co/ByteDance-Seed/BFS-Prover-V2-32B)
[![arXiv](https://img.shields.io/badge/arXiv-2508.03614-b31b1b.svg?style=flat)](#)
[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](https://opensource.org/licenses/Apache-2.0)

 </div>

## 1. Introduction

We introduce BFS-Prover-V2, a system designed to address the dual scaling challenges in automated theorem proving: scaling up reinforcement learning (RL) at training time and scaling up computational search at inference time. Our approach incorporates two primary innovations: (1) **A multi-turn off-policy RL framework**: Inspired by AlphaZero, we use an expert iteration pipeline that features adaptive tactic-level data filtering and periodic retraining. This overcomes the performance plateaus that typically limit long-term learning in LLM agents, enabling continuous improvement. (2) **A planner-enhanced multi-agent search architecture**: At inference time, a high-level planner model decomposes complex theorems into simpler subgoals. This hierarchical approach dramatically reduces the search space, allowing a team of parallel prover agents to collaborate efficiently by leveraging a shared proof cache.

Our flagship model, BFS-Prover-V2, achieves state-of-the-art results on established formal mathematics benchmarks, reaching **95.1%** on the MiniF2F test set and **41.4%** on the challenging ProofNet benchmark. This performance significantly surpasses prior state-of-the-art models, including whole-proof generation models like DeepSeek-Prover-V2 and Goedel-Prover-V2. While demonstrated in formal mathematics, our RL and inference techniques are broadly applicable to other domains requiring long-horizon reasoning and complex search.

## 2. Benchmark Performance

The charts and table below demonstrate the state-of-the-art performance of BFS-Prover-V2. Our system is evaluated against other leading models on the MiniF2F and ProofNet benchmarks, showcasing its superior performance.

<div align="center">
  <table style="margin: 0 auto;">
    <thead>
      <tr>
        <th>Model</th>
        <th>MiniF2F-test Pass Rate</th>
        <th>ProofNet-test Pass Rate</th>
      </tr>
    </thead>
    <tbody>
      <tr><td><strong>BFS-Prover-V2 (Ours)</strong></td><td><strong>95.1%</strong></td><td><strong>41.4%</strong></td></tr>
      <tr><td>Goedel-Prover-V2-32B</td><td>90.4%</td><td>N/A</td></tr>
      <tr><td>Kimina-Prover-72B</td><td>84.8%</td><td>38.3%</td></tr>
      <tr><td>DeepSeek-Prover-V2-671B</td><td>83.2%</td><td>35.5%</td></tr>
    </tbody>
  </table>
    <caption align="bottom"><strong>Table 1</strong>: <em>Performance comparison on the MiniF2F and ProofNet test sets. BFS-Prover-V2 significantly outperforms previous state-of-the-art models.</em>
</div>
<br>
<figure>
  <div class="fig-row">
    <div class="panel panel-1" style="width:100%;">
      <img src="https://github.com/ByteDance-Seed/BFS-Prover-V2/blob/main/assets/tactic_ppl.png?raw=true" alt="…">
    </div>
  </div>
  <figcaption>
  <strong>Figure 1</strong>: <em>Adaptive tactic-level data filtering. We filter out low-perplexity (too easy) and high-perplexity (too noisy) tactics, training only on the central "goldilocks" zone. This creates an automated curriculum, ensuring the model continuously learns at the edge of its capabilities.</em>
  </figcaption>
</figure>

## 3. Compelling Scaling Performance

<figure>
  <div align="center">
    <img
      src="https://github.com/ByteDance-Seed/BFS-Prover-V2/blob/main/assets/exit_progress.png?raw=true"
      alt="Sustained Performance Improvement through Expert Iteration"
      width="80%"
    />
  </div>
  <figcaption>
    <strong>Figure 2</strong>: <em>Sustained performance improvement on MiniF2F through our expert iteration pipeline. Performance steadily increases but can plateau. Periodic retraining (red squares) acts as a "soft reset," allowing the model to escape local optima and achieve a new, higher performance ceiling.</em>
  </figcaption>
</figure>

The scaling curve above shows how our training-time innovations lead to sustained, long-term improvement. The combination of adaptive data filtering and periodic retraining allows the model to continuously break through performance plateaus, a key challenge in RL for LLMs.

## 4. Model Downloads

We release our BFS-Prover-V2 models to foster future research in automated reasoning and reinforcement learning.

<div align="center">
  
| Model | Download |
| -------- | -------- |
|    BFS-Prover-V2-32B    |   [🤗Download](https://huggingface.co/ByteDance-Seed/BFS-Prover-V2-32B)    |
|    BFS-Prover-V2-8B    |   [🤗Download](https://huggingface.co/ByteDance-Seed/BFS-Prover-V2-8B)    |

</div>

## 5. Environment Setup

Our system uses Lean 4 and the `Leandojo` library for programmatic interaction with the Lean compiler. Please refer to the following instructions to set up the environment.

### Requirements

* Supported platform: Linux
* Python 3.10

### Installation

1. **Install Lean 4**

   Follow the instructions on the [Lean 4 installation page](https://leanprover.github.io/lean4/doc/quickstart.html) to set up Lean 4.

2. **Clone the repository**

```sh
git clone --recurse-submodules https://github.com/ByteDance-Seed/BFS-Prover-V2.git
cd BFS-Prover-V2
```

3. **Install required packages**
Our system relies on `Leandojo` for interaction with the Lean environment.
```sh
conda env create -f environment.yml
conda activate bfs-prover
```

If you encounter installation errors, please try installing dependencies manually.

4. **Build Mathlib4**

```sh
cd mathlib4
lake build
```

5. **Test Lean 4 and Leandojo installation**

```sh
cd ..
python lean_compiler/test_connection.py 
```
If you encounter any errors, please ensure Lean 4 is correctly installed and `mathlib4` is built successfully.

## 6. Quick Start
You can directly use [Huggingface's Transformers](https://github.com/huggingface/transformers) for model inference.

```python
from transformers import AutoModelForCausalLM, AutoTokenizer
import torch
torch.manual_seed(30)

model_id = "ByteDance-Seed/BFS-Prover-V2-32B"
tokenizer = AutoTokenizer.from_pretrained(model_id)
model = AutoModelForCausalLM.from_pretrained(model_id, device_map="auto", torch_dtype=torch.bfloat16, trust_remote_code=True)


formal_statement = """
import Mathlib
import Aesop

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat


theorem square_equation_solution {x y : ℝ} (h : x^2 + y^2 = 2*x - 4*y - 5) : x + y = -1 := by
  sorry
""".strip()

prompt = """
Please provide a proof for the following Lean 4 theorem:

```lean4
{}
```
""".strip()

chat = [
  {"role": "user", "content": prompt.format(formal_statement)},
]

inputs = tokenizer.apply_chat_template(chat, tokenize=True, add_generation_prompt=True, return_tensors="pt").to(model.device)

import time
start = time.time()
outputs = model.generate(inputs, max_new_tokens=4096)
print(tokenizer.batch_decode(outputs))
print(time.time() - start)
```

## 7. Batch Inference and Multi-Agent Search

Our system's full power is realized through its planner-enhanced multi-agent search architecture. At inference time, a high-level planner decomposes a complex theorem into simpler subgoals, which are then distributed to multiple parallel prover agents. These agents work collaboratively, sharing results through a common proof cache to solve the theorem efficiently.

To run batch inference using this architecture, use the following script:
```sh
bash scripts/multi_agent_search.sh
```


### 8. Citation
```bibtex
@article{xin2025bfsproverv2,
  title={Scaling up Multi-Turn Off-Policy RL and Multi-Agent Tree Search for LLM Step-Provers},
  author={Xin, Ran and Zheng, Zeyu and Nie, Yanchen and Xiao, Xia and Yuan, Kun and Shen, Kai},
  journal={arXiv preprint arXiv:2508.03614},
  year={2025}
}
```